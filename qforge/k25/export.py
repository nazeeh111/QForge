"""Lower and optimize the pinned K25 circuit in a common Clifford+T model.

The reducer makes no numerical approximations. The separate verifier reads
actual OpenQASM and compares each block against the frozen Op102 export.
"""

import argparse
from pathlib import Path

from .replay import read_ops


def bits(mask):
    while mask:
        lsb = mask & -mask
        yield lsb.bit_length() - 1
        mask ^= lsb


def mask(flag, wires):
    value = int(flag) << 100
    for w in wires:
        value ^= 1 << w
    return value


def visits(g):
    _, t, pos, neg, const, last = g
    current = 0
    seq = []
    for group, phase in ((pos, "t"), (neg, "tdg")):
        for flag, ws in group:
            current ^= mask(flag, ws)
            seq.append((current, phase))
    if current != mask(const, last):
        raise ValueError("nonclosing H gadget")
    return seq


def route(seq):
    """Nearest insertion and 2-opt on signed parity visits with Hamming distances."""
    seq = list(seq)
    cycle = [(0, "")]
    while seq:
        _, i, j = min(
            ((x ^ a).bit_count() + (x ^ b).bit_count() - (a ^ b).bit_count(), i, j)
            for i, (x, _) in enumerate(seq)
            for j, ((a, _), (b, _)) in enumerate(zip(cycle, cycle[1:] + cycle[:1]))
        )
        cycle.insert(j + 1, seq.pop(i))
    cycle.append((0, ""))
    while True:
        change, i, j = min(
            (
                (cycle[i - 1][0] ^ cycle[j][0]).bit_count()
                + (cycle[i][0] ^ cycle[j + 1][0]).bit_count()
                - (cycle[i - 1][0] ^ cycle[i][0]).bit_count()
                - (cycle[j][0] ^ cycle[j + 1][0]).bit_count(),
                i,
                j,
            )
            for i in range(1, len(cycle) - 2)
            for j in range(i + 1, len(cycle) - 1)
        )
        if change >= 0:
            return cycle[1:-1]
        cycle[i : j + 1] = cycle[i : j + 1][::-1]


def hg(g, seq=None):
    t = g[1]
    gates = [("h", t)]
    if seq is None:
        for group, kind in ((g[2], "t"), (g[3], "tdg"), ([(g[4], g[5])], None)):
            for flag, wires in group:
                if flag:
                    gates.append(("x", t))
                gates.extend(("cx", c, t) for c in wires)
                if kind:
                    gates.append((kind, t))
    else:
        at = 0
        for to, kind in seq + [(0, None)]:
            for i in bits(at ^ to):
                gates.append(("x", t) if i == 100 else ("cx", i, t))
            if kind:
                gates.append((kind, t))
            at = to
    return gates + [("h", t), ("sdg", t)]


def and4(a, b, t):
    return [
        ("h", t),
        ("cx", b, t),
        ("tdg", t),
        ("cx", a, t),
        ("t", t),
        ("cx", b, t),
        ("tdg", t),
        ("cx", a, t),
        ("t", t),
        ("h", t),
        ("s", t),
    ]


def quadratic(edges, linear):
    """Reduce a quadratic phase over GF(2) by congruence operations.

    Conjugating by CX(a,b) substitutes b+a for b. This toggles row a by
    row b, except that ab contributes a linear a through a*a = a.
    Only accept a move if it saves more than its two CNOTs.
    """
    graph = [0] * 100
    z = mask(False, linear)
    for a, b in edges:
        graph[a] ^= 1 << b
        graph[b] ^= 1 << a
    rotations = []
    while True:
        active = [i for i, v in enumerate(graph) if v]
        best = (0, 0, 0)
        for b in active:
            if graph[b].bit_count() < 3:
                continue
            for a in active:
                if a == b:
                    continue
                toggled = graph[b] & ~(1 << a)
                diff = graph[a].bit_count() - (graph[a] ^ toggled).bit_count()
                if ((graph[b] >> a) ^ (z >> b)) & 1:
                    diff += 1 if z >> a & 1 else -1
                best = max(best, (diff, a, b))
        saved, a, b = best
        if saved <= 2:
            break
        rotations.append(("cx", a, b))
        if ((graph[b] >> a) ^ (z >> b)) & 1:
            z ^= 1 << a
        toggled = graph[b] & ~(1 << a)
        graph[a] ^= toggled
        for j in bits(toggled):
            graph[j] ^= 1 << a
    diag = [("cz", a, b) for a, row in enumerate(graph) for b in bits(row) if a < b]
    diag.extend(("z", a) for a in bits(z))
    return rotations + diag + rotations[::-1]


def cancel(block):
    """Cancel commuting self-inverse Clifford pairs. Preserve gate order otherwise."""
    out = []
    for g in block:
        if g[0] in ("cz", "z"):
            out.append(g)
            continue
        for i in reversed(range(len(out))):
            h = out[i]
            if h == g:
                del out[i]
                break
            if h[0] not in ("x", "cx") or g[-1] in h[1:-1] or h[-1] in g[1:-1]:
                out.append(g)
                break
        else:
            out.append(g)
    return out


def blocks(ops):
    start = 0
    for i, g in enumerate(ops):
        if g[0] not in ("x", "cx", "z", "cz"):
            if i > start:
                yield start, ops[start:i]
            yield i, [g]
            start = i + 1
    if start < len(ops):
        yield start, ops[start:]


def lower(block, opt):
    g = block[0]
    if g[0] in ("x", "cx", "z", "cz"):
        result = list(map(tuple, block))
        return cancel(result) if opt else result
    if g[0] == "hg":
        return hg(g)
    if g[0] == "and":
        return and4(*g[1:])
    if g[0] == "unand":
        _, a, b, t = g
        fix = [("cz", a, b)]
    elif g[0] == "unquad":
        _, edges, linear, t = g
        fix = (
            quadratic(edges, linear)
            if opt
            else [("cz", a, b) for a, b in edges] + [("z", a) for a in linear]
        )
    else:
        raise ValueError("unsupported macro")
    return [("h", t), ("measure", t)] + [("if_" + op, *w) for op, *w in fix] + [("if_x", t)]


def xor_basis(rows, can_mix_constant):
    """Find cheaper GF(2) rows by elementary XORs, paying for their inverses.

    A replacement of row a by a+b saves weight |a|-|a+b|. The control
    basis then uses CX(a,b) on entry, and its inverse on exit. Row 100
    represents the constant and cannot be the target of such a change.
    """
    rows = dict(rows)
    prep = []
    while True:
        best = (2, -1, -1)
        for b, rb in rows.items():
            if b == 100 or rb.bit_count() < 3:
                continue
            for a, ra in rows.items():
                if a == b:
                    continue
                gain = ra.bit_count() - (ra ^ rb).bit_count()
                if gain > best[0]:
                    best = gain, a, b
        _, a, b = best
        if a < 0:
            return prep, rows
        rows[a] ^= rows[b]
        if a == 100 and not can_mix_constant:
            raise ValueError("non-wire target")
        prep.append(("x", b) if a == 100 else ("cx", a, b))


def factor_visits(candidate):
    """Reuse temporary changes of control basis across all parity visits."""
    t = candidate[0][1]
    rotations, rows = [], {}
    for op, *w in candidate[1:-2]:
        if op in ("t", "tdg"):
            rotations.append((op, t))
        else:
            j = 100 if op == "x" else w[0]
            rows[j] = rows.get(j, 0) ^ (1 << len(rotations))
    change, rows = xor_basis(rows, True)
    body = []
    for i in range(len(rotations) + 1):
        for j, row in sorted(rows.items()):
            if row >> i & 1:
                body.append(("x", t) if j == 100 else ("cx", j, t))
        if i < len(rotations):
            body.append(rotations[i])
    return [candidate[0]] + change + body + change[::-1] + candidate[-2:]


def rectangle(group):
    """Two-sided factoring of a rectangular XOR network (sources disjoint
    from destinations). Row reduction on the target side runs transposed.
    """
    if len(group) < 5:
        return group
    sources = {}
    for g in group:
        c = g[1] if g[0] == "cx" else 100
        sources[c] = sources.get(c, 0) ^ (1 << g[-1])
    change, sources = xor_basis(sources, True)
    targets = {}
    for c, ts in sources.items():
        for t in bits(ts):
            targets[t] = targets.get(t, 0) ^ (1 << c)
    target_change, targets = xor_basis(targets, False)
    change.extend(("cx", b, a) for _, a, b in target_change)
    core = [("x", t) if c == 100 else ("cx", c, t) for t, cs in targets.items() for c in bits(cs)]
    result = change + core + change[::-1]
    return result if len(result) < len(group) else group


def factor_affine(gates):
    active, controls, targets = [], set(), set()
    result = []
    for gate in gates:
        if (
            gate[0] in ("z", "cz")
            or gate[-1] in controls
            or (gate[0] == "cx" and gate[1] in targets)
        ):
            result.extend(rectangle(active))
            active, controls, targets = [], set(), set()
        if gate[0] in ("z", "cz"):
            result.append(gate)
        else:
            active.append(gate)
            targets.add(gate[-1])
            if gate[0] == "cx":
                controls.add(gate[1])
    return cancel(result + rectangle(active))


def schedule(before, gates, t_only):
    levels = before.copy()
    for kind, *w in gates:
        if kind == "measure" or kind.startswith("if_"):
            w.append(100)
        height = max(levels[i] for i in w) + int(not t_only or kind in ("t", "tdg"))
        for i in w:
            levels[i] = height
    return levels


def plan(ops, opt):
    parts = [(i, block, lower(block, opt)) for i, block in blocks(ops)]
    if not opt:
        return parts
    # Compute a critical-path bound through the not-yet-reordered suffix.
    # Forward and backward longest paths meet on any of the 100 wires or m.
    remaining = {}
    tail = [0] * 101
    for i, block, gates in reversed(parts):
        if block[0][0] in ("hg", "x", "cx", "z", "cz"):
            remaining[i] = tail
        tail = schedule(tail, reversed(gates), True)
    limit = max(tail)
    time = [0] * 101
    layers = time.copy()
    for idx, (i, block, gates) in enumerate(parts):
        if block[0][0] == "hg":
            gadget = block[0]
            seq = visits(gadget)
            options = [gates]
            for tour in (seq, route(seq)):
                for j in range(len(tour)):
                    path = tour[j:] + tour[:j]
                    for path_order in (path, path[::-1]):
                        options.append(hg(gadget, path_order))

            def key(candidate):
                end = schedule(time, candidate, True)
                peak = max(x + y for x, y in zip(end, remaining[i]))
                return (peak > limit, len(candidate), peak, max(schedule(layers, candidate, False)))

            # Consider the shortest rotations in both orientations, plus
            # a basis change on the original order. All paths are validated.
            ranked = sorted(options, key=key)
            trials = [gates] + ranked[:6]
            gates = min([ranked[0]] + [factor_visits(g) for g in trials], key=key)
            parts[idx] = i, block, gates
        elif block[0][0] in ("x", "cx", "z", "cz") and len(gates) >= 5:
            reduced = factor_affine(gates)
            if len(reduced) < len(gates):
                level = schedule(time, reduced, True)
                if max(x + y for x, y in zip(level, remaining[i])) <= limit:
                    gates = reduced
                    parts[idx] = i, block, gates
        time = schedule(time, gates, True)
        layers = schedule(layers, gates, False)
    if max(time) > limit:
        raise ValueError("T-depth limit")
    return parts


def write(ops, path, opt):
    write_blocks(plan(ops, opt), path)


def write_blocks(parts, path):
    with path.open("w", encoding="ascii", newline="\n") as f:
        f.write('OPENQASM 3.0;\ninclude "stdgates.inc";\nqubit[100] q;\nbit[1] m;\n')
        for i, block, lowered in parts:
            f.write(f"// {i} {len(block)}\n")
            for kind, *indices in lowered:
                suffix = ";"
                if kind.startswith("if_"):
                    kind = "if (m == 1) { " + kind[3:]
                    suffix = "; }"
                if kind == "measure":
                    kind = "m[0] = measure"
                f.write(kind + " " + ", ".join(f"q[{i}]" for i in indices) + suffix + "\n")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("ops", type=Path)
    p.add_argument("out", type=Path)
    args = p.parse_args()
    args.out.mkdir(exist_ok=True, parents=True)
    program = read_ops(args.ops)
    for opt, name in ((False, "baseline"), (True, "optimized")):
        path = args.out / (name + ".qasm")
        write(program, path, opt)
        print(name, path.stat().st_size)
