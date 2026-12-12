"""Synthesize a signed modular addition with XOR-polynomial lookup tables."""

from itertools import groupby

INVERSE = {"r0": "r1", "r1": "r0", "and": "unand", "unand": "and"}


def inverse(ops):
    return [(INVERSE.get(name, name), *w) for name, *w in reversed(ops)]


def ripple(source, output, carry):
    """MAJ/UMA ripple. The most significant source bit is added separately.

    A relative-phase Toffoli is paired with its adjoint on exactly the
    intermediate basis triple of the corresponding MAJ.
    """
    gates = []
    if not source:
        return gates
    triples = list(zip(source, output, [carry] + list(source[:-1])))
    for a, b, c in triples:
        gates.extend([("cx", a, b), ("cx", a, c), ("r0", b, c, a)])
    gates.append(("cx", source[-1], output[-1]))
    for a, b, c in reversed(triples):
        gates.extend([("r1", b, c, a), ("cx", a, c), ("cx", c, b)])
    return gates


def carry_tree(source, output, tmp, model):
    """Gidney-style carry computation. Temporary ANDs use fresh targets."""
    front = []
    back = []
    compute = "and" if model == "adaptive" else "r0"
    clear = INVERSE[compute]
    for i, (a, b, t) in enumerate(zip(source, output, tmp)):
        if i:
            c = tmp[i - 1]
            front.extend([("cx", c, a), ("cx", c, b)])
        front.append((compute, a, b, t))
        if i:
            front.append(("cx", c, t))
        step = ([("cx", c, t)] if i else []) + [(clear, a, b, t)]
        if i:
            step.append(("cx", c, a))
        step.append(("cx", a, b))
        back = step + back
    return front + ([("cx", tmp[len(source) - 1], output[-1])] if source else []) + back


def mobius(words):
    """In-place GF(2) subset transform. Applying it twice gives the identity."""
    a = list(words)
    stride = 1
    while stride < len(a):
        for i in range(len(a)):
            if i & stride:
                a[i] ^= a[i ^ stride]
        stride *= 2
    return a


def coefficients(addresses, width, polarity, mode):
    """Complete don't-cares or solve a triangular interpolation problem.

    At a missing point of the partially ordered Boolean cube we can set
    the coefficient to zero without constraining any point already visited.
    """
    size = 1 << width
    if mode == "minterm":
        return [(i, val) for i, val in addresses.items() if val], [
            addresses.get(i, 0) for i in range(size)
        ]
    if mode == "zero":
        coeff = mobius([addresses.get(i ^ polarity, 0) for i in range(size)])
    else:
        coeff = [0] * size
        for i in range(size):
            if i ^ polarity not in addresses:
                continue
            v = addresses[i ^ polarity]
            if i:
                j = (i - 1) & i
                while True:
                    v ^= coeff[j]
                    if j == 0:
                        break
                    j = (j - 1) & i
            coeff[i] = v
    values = mobius(coeff)
    return [(i, v) for i, v in enumerate(coeff) if v], [values[i ^ polarity] for i in range(size)]


def xor_products(terms, controls, low, top, scratch, order, adaptive, share, minterm):
    """Conjugate multi-target products by CNOT fanouts. Prefix temporaries
    are returned immediately after their last child. The top (output) bit
    is omitted during the inverse lookup after carry propagation.
    """
    compute, clear = ("and", "unand") if adaptive else ("r0", "r1")
    paths = []
    for mask, value in terms:
        if minterm:
            path = tuple((controls[j], not (mask >> j & 1)) for j in order)
        else:
            path = tuple((controls[j], False) for j in order if mask >> j & 1)
        dests = tuple(q for i, q in enumerate(low) if value >> i & 1)
        high = bool(value >> len(low) & 1)
        if dests or high:
            paths.append((path, dests, high))
    paths.sort()

    def branch(prefix, items, depth):
        result = []
        for key, group in groupby(items, key=lambda item: item[0][:1]):
            group = list(group)
            if not key:
                for _, targets, high in group:
                    for t in (*targets, *([top] if high else [])):
                        result.append(("x", t) if prefix is None else ("cx", prefix, t))
                continue
            x, neg = key[0]
            if neg:
                result.append(("x", x))
            tails = [(path[1:], ts, h) for path, ts, h in group]
            if prefix is None:
                result.extend(branch(x, tails, depth))
            else:
                # Cut the last product into a pivot target without occupying
                # another scratch bit. The later inverse cancels its signs.
                leaf = len(tails) == 1 and not tails[0][0]
                if leaf and not (adaptive and not tails[0][1] and depth < len(scratch)):
                    _, targets, high = tails[0]
                    if targets:
                        pivot = targets[0]
                        fans = [("cx", pivot, t) for t in targets[1:]]
                        if high:
                            fans.append(("cx", pivot, top))
                        result.extend(fans + [("r0", prefix, x, pivot)] + fans[::-1])
                    elif high:
                        result.append(("ccx", prefix, x, top))
                else:
                    if depth >= len(scratch):
                        raise ValueError("workspace")
                    anc = scratch[depth]
                    result.append((compute, prefix, x, anc))
                    result.extend(branch(anc, tails, depth + 1))
                    result.append((clear, prefix, x, anc))
            if neg:
                result.append(("x", x))
        return result

    if share:
        return branch(None, paths, 0)
    return [g for item in paths for g in branch(None, [item], 0)]


def synthesize(s, settings, addresses):
    k = s["bits"]
    p, drop, polarity, mode, order, share, slope, adder = settings
    w = k - p
    controls = list(range(k + drop, 2 * k))
    out = list(range(k))
    anc = list(range(2 * k, 2 * k + s["workspace"]))
    adaptive = s["model"] == "adaptive"
    if adder == "serial":
        if slope or mode != "minterm":
            raise ValueError("serial requires direct minterms")
        gates = serial(k, len(anc), addresses, drop, p)
        n = 2 * k + int(bool(gates))
        table = [addresses.get(x >> drop, 0) << p for x in range(1 << k)]
        return dict(qubits=n, ops=[list(g) for g in gates]), table
    terms, values = coefficients(addresses, len(controls), polarity, mode)
    gates = []
    table = [((slope * x) + (values[x >> drop] << p)) % (1 << k) for x in range(1 << k)]

    def add(src, dest, tmp):
        if not src:
            return []
        if adder == "carry":
            if len(tmp) < len(src):
                raise ValueError("workspace")
            return carry_tree(src, dest, tmp, s["model"])
        if not tmp:
            raise ValueError("workspace")
        return ripple(src, dest, tmp[0])

    if slope:
        base = add(list(range(k, 2 * k - 1)), out, anc) + [("cx", 2 * k - 1, k - 1)]
        if slope < 0:
            # Bitwise complement conjugates addition to subtraction.
            invert = [("x", i) for i in out]
            base = invert + base + invert if adder == "carry" and adaptive else inverse(base)
        gates.extend(base)
    if terms:
        used = any(value & ((1 << (w - 1)) - 1) for _, value in terms)
        needed = (w - 1) if used else 0
        if needed > len(anc):
            raise ValueError("workspace")
        low = anc[:needed]
        if not used:
            terms = [(i, value >> (w - 1)) for i, value in terms]
        toggles = [("x", q) for i, q in enumerate(controls) if polarity >> i & 1]
        gates.extend(toggles)

        forward = xor_products(
            terms, controls, low, k - 1, anc[needed:], order, adaptive, share, mode == "minterm"
        )
        gates.extend(forward)
        if used:
            gates.extend(add(low, out[p:], anc[needed:]))
            # Inverting an entire clean temporary-AND sandwich maps it back
            # to another such sandwich with an adjoint pivot.
            gates.extend(inverse([g for g in forward if g[-1] != k - 1]))
        gates.extend(toggles[::-1])
    gates = simplify(gates)
    n = max([2 * k] + [max(g[1:]) + 1 for g in gates])
    return dict(qubits=n, ops=[list(g) for g in gates]), table


def borrowed_mcx(controls, target, n):
    """An exact multiple-control X using one borrowed line per recursion.

    With d initially arbitrary, alternate d ^= A and t ^= d B twice.
    The two d B terms cancel, leaving t ^= A B and restoring d. Each
    subroutine can borrow inactive controls from the other half.
    """
    if len(controls) <= 2:
        return [(("x", "cx", "ccx")[len(controls)], *controls, target)]
    dirty = next((j for j in range(n) if j != target and j not in controls), None)
    if dirty is None:
        raise ValueError("workspace")
    split = (len(controls) + 1) // 2
    left = borrowed_mcx(controls[:split], dirty, n)
    right = borrowed_mcx(controls[split:] + [dirty], target, n)
    return left + right + left + right


def serial(k, workspace, addresses, drop, p):
    """Select a bin into a flag, then add its signed constant in place.

    This is a high-cost, single-workspace alternative. Each increment is a
    descending sequence controlled by the flag and the original lower bits.
    """
    out = []
    if not any(addresses.values()):
        return out
    if not workspace:
        raise ValueError("workspace")
    flag = 2 * k
    select = list(range(k + drop, 2 * k))
    marker = borrowed_mcx(select, flag, flag + 1)
    for address, residual in sorted(addresses.items()):
        if not residual:
            continue
        invert = [("x", q) for j, q in enumerate(select) if not (address >> j & 1)]
        out.extend(invert + marker)
        v = residual << p
        negative = (1 << k) - v
        if negative.bit_count() < v.bit_count():
            v = negative
            complement = [("x", i) for i in range(p, k)]
        else:
            complement = []
        out.extend(complement)
        for i in range(p, k):
            if v >> i & 1:
                for j in reversed(range(i, k)):
                    out.extend(borrowed_mcx([flag] + list(range(i, j)), j, flag + 1))
        out.extend(complement + marker + invert)
    return out


def simplify(ops):
    """Cancel inverse pairs separated only by disjoint operations."""
    stack = []
    for op in ops:
        touched = set(op[1:])
        for i in range(len(stack) - 1, -1, -1):
            if touched.isdisjoint(stack[i][1:]):
                continue
            if stack[i] == (INVERSE.get(op[0], op[0]), *op[1:]):
                del stack[i]
            else:
                stack.append(op)
            break
        else:
            stack.append(op)
    return stack
