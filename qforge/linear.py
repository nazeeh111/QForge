"""Piecewise affine synthesis for high-precision signed arctangent.

Separate high-intercept lookup permits a shorter product register. A pair
of additions around controlled complementation gives a conditional, shifted
addition without copying an entire multiplicand. Borrowed high padding is
restored by subtraction. Both transformations are checked as whole stages.
"""

import math
from fractions import Fraction
from hashlib import sha256
from pathlib import Path

from . import check as v
from . import lower, widecheck
from .circuit import carry_tree, inverse, ripple


def coefficients(k, d, p, g, folded=False):
    scale = 1 << (k - 2)
    length = 1 << d
    result = []
    for h in range(1 << (k - d - int(folded))):
        x = v.signed(h << d, k)
        if abs(x) > scale:
            result.append([0, 0])
            continue
        y = scale * math.atan(x / scale)
        if x == scale:
            b = 0
            base = y
        else:
            end = scale * math.atan((x + length) / scale)
            b = round((end - y) * (1 << g) / length)
            # Balance the slope rounding error at both ends, and recenter
            # the chord in the known one-sided curvature interval.
            base = (y + end - length * b / (1 << g)) / 2 + math.copysign(
                length**2 / (24 * scale), x or 1
            )
        c = (round(base * (1 << p)) + (1 << (p - 1))) % (1 << (k + p))
        result.append([c, b])
    return result


def lookup(words, selection, targets, scratch, adaptive):
    """MSB-first unary iteration with constant-subtree pruning."""
    make, erase = ("and", "unand") if adaptive else ("r0", "r1")
    result = []

    def visit(first, last, depth, parent):
        value = words[first]
        if all(value == words[i] for i in range(first + 1, last)):
            for j, t in enumerate(targets):
                if value >> j & 1:
                    result.append(("x", t) if parent is None else ("cx", parent, t))
            return
        q = selection[-1 - depth]
        mid = (first + last) // 2
        if parent is None:
            result.append(("x", q))
            visit(first, mid, depth + 1, q)
            result.append(("x", q))
            visit(mid, last, depth + 1, q)
        else:
            a = scratch[depth - 1]
            result.extend([("x", q), (make, parent, q, a), ("x", q)])
            visit(first, mid, depth + 1, a)
            result.append(("cx", parent, a))
            visit(mid, last, depth + 1, a)
            result.append((erase, parent, q, a))

    visit(0, len(words), 0, None)
    return result


def add(src, dst, carry, clean, borrow):
    """Add zero-extended src, borrowing the high bits if necessary.

    The first add contributes src + 2^s D, where D is the unknown borrowed
    word and s includes any clean padding. Undo D on the high suffix.
    """
    m = len(dst)
    low = src[: m - 1]
    low = low + clean[: m - 1 - len(low)]
    extra = m - 1 - len(low)
    dirty = borrow[:extra]
    if len(dirty) != extra:
        raise ValueError("insufficient borrowed lines")
    ops = ripple(low + dirty, dst, carry)
    if len(src) >= m:
        ops.append(("cx", src[m - 1], dst[-1]))
    if dirty:
        ops.extend(inverse(ripple(dirty, dst[len(low) :], carry)))
    return ops


def fold(x, b, clean, adaptive):
    """Retain the sign, conditionally negate the low word and complement b.

    The carry chain increments the complemented low word only on sign one.
    The transform is an involution, including on the most negative code.
    """
    sign, low = x[-1], x[:-1]
    make, erase = ("and", "unand") if adaptive else ("r0", "r1")
    ops = [("cx", sign, t) for t in low + b]
    carry = [sign] + clean[: len(low) - 1]
    for i in range(len(low) - 1):
        ops.append((make, carry[i], low[i], carry[i + 1]))
    for i in reversed(range(len(low))):
        if i + 1 < len(low):
            ops.append((erase, carry[i], low[i], carry[i + 1]))
        ops.append(("cx", carry[i], low[i]))
    return ops


def recode(d, b, x, acc, slope, carry, clean):
    """One signed addition per offset bit, with common borrowed high bits.

    Let A=2*acc+b_top, T=2^r, R the borrowed word, L=2^d-1 and u the
    offset. The d additions translate A by (2u-L)B + T(L*R+L-u).
    The next two contribute L*(B-T*(R+1)); the last contributes T*u.
    This leaves an even increment 2uB for every R and every b_top.
    """
    a = [b[-1]] + acc
    r = len(slope)
    borrowed = b[: len(a) - r]
    if not 0 < len(a) - r < len(b):
        raise ValueError("recoding width")
    extended = slope + borrowed
    stages = []
    for i in range(d):
        # Complement the low r bits and use the negative control as carry.
        # This adds T-B when the offset bit is zero and B when it is one.
        before = [("x", x[i])] + [("cx", x[i], t) for t in slope]
        group = add(extended, a[i:], x[i], [], [])
        stages.append(before + group + inverse(before))
    for shift in (d, 0):
        flip = [("x", t) for t in borrowed[: len(a) - r - shift]]
        group = add(extended, a[shift:], carry, [], [])
        stages.append(flip + (group if shift else inverse(group)) + flip)
    stages.append(add(x[:d], a[r:], carry, clean, b[:-1]))
    return stages


def schedule(s, coeff, plan):
    k = s["bits"]
    d, p, g, split, space, residual, folded, recoded = plan
    w = (d if split else k) + g - 3 * int(residual)
    r = g - 1 if residual else g + 1
    b = list(range(k))
    x = list(range(k, 2 * k))
    ws = list(range(2 * k, 2 * k + space))
    adaptive = s["model"] == "adaptive"
    carry = ws[-1]
    ops, ends = [], []

    def emit(group):
        ops.extend(group)
        ends.append(len(ops))

    address = x[d:-1] if folded else x[d:]
    if folded:
        reflection = fold(x, b, ws, adaptive)
        emit(reflection)
    if split:
        high = ws[:k]
        a = lookup([c >> p for c, _ in coeff], address, high, ws[k:], adaptive)
        emit(a)
        emit(add(high, b, carry, [], []))
        emit(a)
    acc = ws[:w]
    slope = ws[w : w + r]
    clean = ws[w + r : -1]
    bits = acc[g - p : g if split else w]
    if residual:
        words = []
        for j, (c, a) in enumerate(coeff):
            first = v.signed(j << d, k)
            if abs(first) > 1 << (k - 2):
                words.append(0)
                continue
            z = v.signed(c, k + p) - (first << p)
            drop = (1 << g) - a if first < 1 << (k - 2) else 0
            if not 0 <= drop < 1 << r:
                raise ValueError("residual slope")
            words.append((z % (1 << len(bits))) | (drop << len(bits)))
    else:
        words = [(c & ((1 << len(bits)) - 1)) | (a << len(bits)) for c, a in coeff]
    load = lookup(
        words,
        address,
        bits + slope,
        acc[: g - p] + (acc[g:] if split else []) + clean + [carry],
        adaptive,
    )
    emit(load)
    if recoded:
        steps = recode(d, b, x, acc, slope, carry, clean)
    else:
        steps = []
        for i in range(d):
            # Controlled complementation conjugates translation by its inverse.
            target = [b[-1]] + acc if not i else acc[i - 1 :]
            fwd = add(slope, target, carry, clean, b[:-1])
            toggle = [("cx", x[i], t) for t in target]
            steps.append(fwd + toggle + inverse(fwd) + toggle)
    if residual:
        steps = [inverse(group) for group in steps]
    for group in steps:
        emit(group)
    to_output = add(acc[g:], b, carry, clean, x)
    if residual:
        # Signed extension subtracts one unit at the high boundary iff negative.
        to_output += inverse(add([acc[-1]], b[k - 3 :], carry, clean, x))
    emit(to_output)
    for group in reversed(steps):
        emit(inverse(group))
    emit(load)
    if residual:
        # With the address and slope now clean, all carry bits are reusable.
        if adaptive and len(ws) >= k - 1:
            emit(carry_tree(x[:-1], b, ws, s["model"]) + ([] if folded else [("cx", x[-1], b[-1])]))
        else:
            emit(add(x[:-1] if folded else x, b, carry, [], []))
    if folded:
        emit(inverse(reflection))
    return dict(qubits=2 * k + space, ends=ends, ops=ops)


def plans(s):
    k = s["bits"]
    count = 0
    for d in range(min(k - 2, (k - 2) // 2 + 2), max(0, k - 15), -1):
        for offset, p in (
            (1, 3),
            (2, 2),
            (2, 3),
            (0, 4),
            (1, 4),
            (3, 4),
            (0, 2),
            (1, 2),
            (3, 2),
            (2, 4),
            (1, 1),
            (3, 3),
        ):
            g = d + offset
            if g < p:
                continue
            for folded, split, residual in (
                (True, False, True),
                (True, True, False),
                (True, False, False),
                (False, False, True),
                (False, True, False),
                (False, False, False),
            ):
                w = g + (d if split else k) - 3 * int(residual)
                r = g - 1 if residual else g + 1
                m = k - d - int(folded)
                # Peak allocation includes the selector stack only during lookup.
                minimum = max(
                    w + r + 1,
                    k - 2 if folded else 0,
                    (p if split else k + p - 3 * int(residual)) + r + m - 1,
                    k + m - 1 if split else 0,
                )
                useful = max(w - r, k - d - 1 if split else 0)
                space = (
                    minimum
                    if s["objective"] == "space"
                    else max(minimum, min(s["workspace"], w + r + 1 + useful))
                )
                for recoded in (True, False) if (residual or split) else (False,):
                    if count >= s["budget"]:
                        return
                    count += 1
                    yield d, p, g, split, space, residual, folded, recoded


def search(s, *, proposals=None):
    """Rank analytical, conservative approximations before gate synthesis.

    The estimate charges all nonconstant prefixes within both valid halves
    plus the isolated +1 path. Reported counts only come from the final QASM.
    """
    widecheck.specification(s)
    k = s["bits"]
    scale = 1 << (k - 2)
    trials = []
    ranked = []
    for plan in plans(s) if proposals is None else proposals:
        if len(trials) >= s["budget"]:
            break
        d, p, g, split, space, residual, folded, recoded = plan
        trial = dict(
            offset_bits=d,
            intercept_bits=p,
            guard_bits=g,
            split=split,
            residual=residual,
            folded=folded,
            recoded=recoded,
            workspace=space,
        )
        idx = len(trials)
        trials.append(trial)
        # Worst-case proposal bound from rounding. Authoritative acceptance
        # uses exact enclosures at both endpoints of every bin.
        radius = (
            Fraction(1, 2)
            + Fraction(1, 2 << p)
            + Fraction(1 << d, 4 << g)
            + Fraction(1 << (2 * d), 24 * scale)
        )
        if space > s["workspace"]:
            trial["status"] = "workspace"
            continue
        if radius > v.frac(s["tolerance"]) * scale:
            trial["status"] = "accuracy"
            continue
        width = (d if split else k) + g - 3 * int(residual)
        r = g - 1 if residual else g + 1
        clean = space - width - r - 1

        def carries(n, r):
            return n - 1 + max(0, n - 1 - r - clean)

        multiply = 4 * sum(carries(width + 1 - i, r) for i in range(d))
        if recoded:
            multiply = 2 * (
                sum(width - i for i in range(d)) + 2 * width - d + carries(width + 1 - r, d)
            )
        adder = 8 * (multiply + carries(k, width - g) + int(split) * (k - 1))
        if residual:
            adder += (4 if s["model"] == "adaptive" else 8) * (k - 1) + 8 * carries(3, 1)
        if folded:
            adder += (8 if s["model"] == "adaptive" else 16) * (k - 2)
        active = (1 << (k - d - 1 - int(folded))) + (k - d - int(folded))
        lookup_t = (4 if s["model"] == "adaptive" else 8) * active * 2 * (1 + int(split))
        t = adder + lookup_t
        gates = 3 * t + active * (k + p + g + 1)
        trial.update(status="screened", t_estimate=t, gates_estimate=gates)
        first = {"space": space, "t": t, "gates": gates}[s["objective"]]
        ranked.append(((first, t, space, gates), idx, plan))
    for _, idx, plan in sorted(ranked):
        d, p, g, split, space, residual, folded, recoded = plan
        coeff = coefficients(k, d, p, g, folded)
        e, _ = widecheck.numerical(k, d, p, g, coeff, folded)
        if e > v.frac(s["tolerance"]):
            trials[idx]["status"] = "rejected"
            continue
        if residual:
            try:
                widecheck.residual_words(k, d, p, g, coeff)
            except v.Rejected:
                trials[idx]["status"] = "residual range"
                continue
        ir = schedule(s, coeff, plan)
        trials[idx]["status"] = "selected"
        return (
            ir,
            dict(
                offset_bits=d,
                intercept_bits=p,
                guard_bits=g,
                split=split,
                residual=residual,
                folded=folded,
                recoded=recoded,
                error_bound=str(e),
                coefficients=coeff,
            ),
            dict(family="segmented", selected=idx, trials=trials),
        )
    raise ValueError("no certified segmented plan at this precision, tolerance and workspace")


def compile_to(s, folder, *, proposals=None):
    folder = Path(folder)
    if folder.exists():
        raise ValueError(f"output already exists: {folder}")
    ir, description, trace = search(s, proposals=proposals)
    raw = lower.qasm(ir["qubits"], ir["ops"]).encode("ascii")
    cert = dict(
        format="qforge/atan-linear/1",
        spec_sha256=v.digest(s),
        **description,
        circuit_sha256=v.digest(ir),
        qasm_sha256=sha256(raw).hexdigest(),
        resources=lower.count(ir["qubits"], ir["ops"]),
        synthesis_error=0,
    )
    folder.mkdir(parents=True)
    for name, obj in [("spec", s), ("search", trace), ("circuit", ir)]:
        with (folder / (name + ".json")).open("xb") as out:
            out.write(v.canonical(obj))
    (folder / "circuit.qasm").write_bytes(raw)
    (folder / "certificate.json").write_bytes(v.canonical(cert))
    del ir, raw
    return widecheck.check(folder, s)
