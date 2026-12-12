"""Independent verifier for segmented arctangent add-oracles.

The numerical part uses directed integer enclosures and chord curvature.
Lookup stages are checked with packed truth tables. Arithmetic stages are
checked by Boolean equivalence on unrestricted operands using reduced ordered
binary decision diagrams (ROBDDs). This file imports no synthesis code.
"""

from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
from time import perf_counter

if __package__:
    from . import check as v
else:
    import check as v

D = 1 << 80


def specification(s):
    v.need(
        type(s) is dict
        and set(s)
        == {"bits", "domain", "tolerance", "workspace", "function", "model", "objective", "budget"},
        "segmented specification fields",
    )
    v.need(
        s["function"] == "atan" and s["domain"] == ["-1", "1"], "segmented domain must be [-1,1]"
    )
    for name, lo, hi in [("bits", 11, 25), ("workspace", 0, 128), ("budget", 1, 4096)]:
        v.need(type(s[name]) is int and lo <= s[name] <= hi, name)
    v.need(
        s["objective"] in ("t", "space", "gates") and s["model"] in ("unitary", "adaptive"),
        "unsupported cost or gate model",
    )
    v.need(0 < v.frac(s["tolerance"]) <= 2, "tolerance")


def small(p, q):
    """Bounds in units of 2^-80, ending at degrees 63 and 65."""
    v.need(0 <= 2 * p <= q and q > 0, "atan reduction")
    lo = hi = 0
    num, den = p * D, q
    for j in range(33):
        floor, rem = divmod(num, (2 * j + 1) * den)
        ceil = floor + int(bool(rem))
        if j & 1:
            lo -= ceil
            hi -= floor
        else:
            if j != 32:
                lo += floor
            hi += ceil
        num *= p * p
        den *= q * q
    return lo, hi


@lru_cache(maxsize=32768)
def angle(u, s):
    if u < 0:
        a, b = angle(-u, s)
        return -b, -a
    if 2 * u <= s:
        return small(u, s)
    # atan(t) = pi/4 - atan((1-t)/(1+t)), Machin's formula for pi/4.
    a, b = small(1, 5)
    c, d = small(1, 239)
    l, h = small(s - u, s + u)
    return 4 * a - d - h, 4 * b - c - l


def numerical(k, d, p, g, coeff, folded=False):
    """Enclose the error in *radians*, including final rounding.

    In code units the signed curvature of S atan(u/S) has magnitude <=
    2/(3S), since (1+x²)²-3x = (x²-1/3)² + (8/3)(x-9/16)² + 13/288.
    Thus the gap to its chord is at most L²/(12S). Its sign is fixed
    on each bin. The approximation's deviation from the chord is affine.
    """
    v.need(
        all(type(x) is int for x in (k, d, p, g))
        and 1 <= d <= k - 2
        and k - d <= 14
        and 1 <= p <= g <= 32,
        "coefficient widths",
    )
    scale = 1 << (k - 2)
    length = 1 << d
    v.need(type(folded) is bool, "fold flag")
    v.need(
        type(coeff) is list and len(coeff) == 1 << (k - d - int(folded)), "coefficient table size"
    )
    curve = (D * length**2 + 12 * scale - 1) // (12 * scale)
    worst = 0
    attained = None
    for j, row in enumerate(coeff):
        v.need(type(row) is list and len(row) == 2, "coefficient pair")
        intercept, slope = row
        v.need(
            type(intercept) is int
            and 0 <= intercept < 1 << (k + p)
            and type(slope) is int
            and 0 <= slope <= 1 << g,
            "coefficient outside register",
        )
        first = v.signed(j << d, k)
        if abs(first) > scale:
            continue
        # +1 is represented by the first code in a final singleton bin.
        last = first + length if first < scale else first
        z0 = v.signed(intercept, k + p) * (D >> p) - D // 2
        z1 = z0 + (last - first) * slope * (D >> g)
        v.need(-2 * scale * D <= z0 + D // 2 and z1 + D // 2 < 2 * scale * D, "signed overflow")
        a, b = angle(first, scale)
        c, e = angle(last, scale)
        low = min(z0 - scale * b, z1 - scale * e)
        high = max(z0 - scale * a, z1 - scale * c)
        if first < 0:
            high += curve
        elif first != last:
            low -= curve
        error = max(-low, high) + D // 2
        if error > worst:
            worst, attained = error, first
    return F(worst, scale * D), attained


class BDD:
    """Unique table and memoized Shannon apply. Nodes 0 and 1 are constants."""

    def __init__(self):
        self.nodes = [(10**6, 0, 0), (10**6, 1, 1)]
        self.unique = {}
        self.cache = {}

    def node(self, level, a, b):
        if a == b:
            return a
        key = (level, a, b)
        if key not in self.unique:
            self.unique[key] = len(self.nodes)
            self.nodes.append(key)
        return self.unique[key]

    def apply(self, is_xor, a, b):
        if a > b:
            a, b = b, a
        if a == b:
            return 0 if is_xor else a
        if not a:
            return b if is_xor else 0
        if not is_xor and a == 1:
            return b
        key = (is_xor, a, b)
        if key not in self.cache:
            la, a0, a1 = self.nodes[a]
            lb, b0, b1 = self.nodes[b]
            if la < lb:
                b0 = b1 = b
            if lb < la:
                a0 = a1 = a
            self.cache[key] = self.node(
                min(la, lb), self.apply(is_xor, a0, b0), self.apply(is_xor, a1, b1)
            )
        return self.cache[key]

    def xor(self, a, b):
        return self.apply(True, a, b)

    def both(self, a, b):
        return self.apply(False, a, b)


def simulate(ops, initial, one, xor, both):
    q = initial.copy()
    sign = 0
    for op in ops:
        name, *w = op
        t = w[-1]
        if name == "x":
            bit = one
        elif name == "cx":
            bit = q[w[0]]
        else:
            bit = both(q[w[0]], q[w[1]])
            if name == "and":
                v.need(q[t] == 0, "dirty AND")
            elif name == "unand":
                v.need(q[t] == bit, "wrong measurement inverse")
            elif name == "r0":
                sign = xor(sign, both(bit, q[t]))
            elif name == "r1":
                sign = xor(sign, both(bit, xor(one, q[t])))
        q[t] = xor(q[t], bit)
    v.need(sign == 0, "uncanceled phase")
    return q


def lookup(ops, k, n, d, outputs, values, unload):
    """All addresses. Untouched b and low input wires are syntactically excluded."""
    size = 1 << (k - d)
    full = (1 << size) - 1
    state = [0] * n
    for j in range(k - d):
        state[k + d + j] = v.bitplane(j, full)
    for op in ops:
        v.need(min(op[1:]) >= k + d, "lookup aliases protected wires")
    loaded = state.copy()
    for j, t in enumerate(outputs):
        loaded[t] = sum(((z >> j) & 1) << a for a, z in enumerate(values))
    a, b = (loaded, state) if unload else (state, loaded)
    v.need(simulate(ops, a, full, int.__xor__, int.__and__) == b, "lookup or reset mismatch")


def addition(
    ops,
    n,
    arbitrary,
    dest,
    src,
    *,
    shift=0,
    control=None,
    subtract=False,
    signed=False,
    priority=(),
    digit=None,
    low_width=None,
    complement_high=False,
):
    """Compare a whole stage, including all borrowed bits and the phase.

    Ordering affects size only. Every arbitrary wire gets its own variable.
    Zero-initialized wires must also return to zero. The expected adder uses
    propagate/generate equations, independent of the compiled MAJ/UMA gates.
    """
    algebra = BDD()
    state = [0] * n
    order = dict.fromkeys([*priority, *arbitrary])
    for i, j in enumerate(order):
        if j in arbitrary:
            state[j] = algebra.node(i, 0, 1)
    x, a = algebra.xor, algebra.both
    target = state.copy()
    carry = int(subtract)
    if digit is not None:
        negative = x(1, state[digit])
        carry = x(negative, carry)
    for i, wire in enumerate(dest):
        j = i - shift
        value = state[src[j]] if 0 <= j < len(src) else 0
        if digit is not None and j < low_width:
            value = x(value, negative)
        if complement_high and low_width <= j < len(src):
            value = x(value, 1)
        if signed and j >= len(src):
            value = state[src[-1]]
        if control is not None:
            value = a(value, state[control])
        if subtract:
            value = x(value, 1)
        bit = state[wire]
        prop = x(bit, value)
        target[wire] = x(prop, carry)
        carry = x(a(bit, value), a(prop, carry))
    actual = simulate(ops, state, 1, x, a)
    v.need(actual == target, "arithmetic stage disagreement")
    return len(algebra.nodes)


def reflection(ops, n, k):
    """Check the exact involution on all data and with zero ancillas.

    For sign one the low word represents its additive inverse modulo 2^(k-1).
    Two's-complement negation keeps bits through the first 1, then flips
    all higher bits. The output complement conjugates +z into -z.
    """
    a = BDD()
    q = [0] * n
    sign = q[2 * k - 1] = a.node(0, 0, 1)
    for i in range(2 * k - 1):
        q[i] = a.node(i + 1, 0, 1)
    want = q.copy()
    found = 0
    for i in range(k, 2 * k - 1):
        want[i] = a.xor(q[i], a.both(found, sign))
        found = a.xor(a.xor(found, q[i]), a.both(found, q[i]))
    for i in range(k):
        want[i] = a.xor(q[i], sign)
    v.need(simulate(ops, q, 1, a.xor, a.both) == want, "signed reflection mismatch")
    return len(a.nodes)


def interleave(left, right):
    return [
        side[i]
        for i in range(max(len(left), len(right)))
        for side in (left, right)
        if i < len(side)
    ]


def residual_words(k, d, p, g, coeff):
    """Strip the identity contribution and prove no signed residual wraps.

    The singleton +1 uses only local offset zero. Unconstrained addresses
    have zero residual. The partially valid +1 bin retains its residual.
    """
    result = []
    size = 1 << (k - 2)
    span = 1 << d
    width = k - 3 + p
    bound = 1 << (k - 3 + g - 1)
    for j, (c, a) in enumerate(coeff):
        x = v.signed(j * span, k)
        if not -size <= x <= size:
            result.append(0)
            continue
        base = v.signed(c, k + p) - x * (1 << p)
        slope = 0 if x == size else (1 << g) - a
        v.need(0 <= slope < 1 << (g - 1), "slope residual exceeds compressed width")
        top = base * (1 << (g - p))
        last = top - (0 if x == size else span - 1) * slope
        v.need(-bound <= last <= top < bound, "signed residual overflow")
        result.append(base % (1 << width) + slope * (1 << width))
    return result


def verify_program(s, ir, cert):
    k = s["bits"]
    d, p, g = cert["offset_bits"], cert["intercept_bits"], cert["guard_bits"]
    split = cert["split"]
    folded = cert["folded"]
    recoded = cert["recoded"]
    residual = cert["residual"]
    v.need(
        type(split) is bool and type(residual) is bool and not (split and residual), "layout flags"
    )
    coeff = cert["coefficients"]
    v.need(type(ir) is dict and set(ir) == {"qubits", "ends", "ops"}, "circuit schema")
    n, ends, ops = ir["qubits"], ir["ends"], ir["ops"]
    w = (d if split else k) + g - 3 * int(residual)
    r = g - 1 if residual else g + 1
    v.need(type(n) is int and 2 * k + w + r + 1 <= n <= 2 * k + s["workspace"], "width")
    v.need(
        type(ends) is list
        and type(ops) is list
        and len(ends)
        == 3 + 2 * d + 3 * int(split) + int(residual) + 2 * int(folded) + 6 * int(recoded),
        "stage count",
    )
    for op in ops:
        v.need(type(op) is list and op and type(op[0]) is str, "invalid gate")
        name, *wire = op
        v.need(
            name in ("x", "cx", "ccx", "and", "unand", "r0", "r1")
            and (name != "unand" or s["model"] == "adaptive")
            and len(wire) == {"x": 1, "cx": 2}.get(name, 3)
            and all(type(i) is int and 0 <= i < n for i in wire)
            and len(set(wire)) == len(wire),
            "illegal gate",
        )
    cursor = 0
    stages = iter(ends)

    def take():
        nonlocal cursor
        end = next(stages)
        v.need(type(end) is int and cursor <= end <= len(ops), "invalid stage cut")
        block = ops[cursor:end]
        cursor = end
        return block

    b = list(range(k))
    y = list(range(k, 2 * k))
    aux = list(range(2 * k, n))
    data = b + y
    nodes = []
    if folded:
        nodes.append(reflection(take(), n, k))

    def table(words):
        # The original sign remains an unrestricted address bit. Neither
        # choice may change the lookup or any other wire on return.
        return words * 2 if folded else words

    if split:
        v.need(len(aux) >= k, "truncated high register")
        high = aux[:k]
        values = table([c >> p for c, _ in coeff])
        lookup(take(), k, n, d, high, values, False)
        nodes.append(addition(take(), n, data + high, b, high, priority=interleave(high, b)))
        lookup(take(), k, n, d, high, values, True)
    acc = aux[:w]
    slope = aux[w : w + r]
    loaded = acc[g - p : g if split else w] + slope
    cw = p if split else k + p
    words = (
        residual_words(k, d, p, g, coeff)
        if residual
        else [(c % (1 << cw)) + (a << cw) for c, a in coeff]
    )
    words = table(words)
    lookup(take(), k, n, d, loaded, words, False)
    free = data + acc + slope
    extra = n - 2 * k - w - r - 1
    for subtract in (False, True):
        if recoded:
            # In units of the extended accumulator A=2*acc+b_top, each
            # digit adds 2^i*(T*R + bit*B + (1-bit)*(T-B)).
            # The three corrections have coefficients 2^d, -1, T. Their
            # sum with the digits simplifies to 2*u*B, independent of R.
            # Every stage preserves every non-target bit. The inverse
            # stages use a fresh arbitrary b, including its top bit.
            a = [b[-1]] + acc
            v.need(0 < len(a) - r < k and d <= len(a) - r, "recoding width")
            ext = slope + b[: len(a) - r]
            negative = subtract != residual
            jobs = []
            for i in range(d):
                jobs.append(
                    (
                        a[i:],
                        ext,
                        dict(
                            digit=y[i],
                            low_width=r,
                            subtract=negative,
                            priority=[y[i]] + interleave(ext, a[i:]),
                        ),
                    )
                )
            for shift in (d, 0):
                jobs.append(
                    (
                        a[shift:],
                        ext,
                        dict(
                            complement_high=True,
                            low_width=r,
                            subtract=negative != (shift == 0),
                            priority=interleave(ext, a[shift:]),
                        ),
                    )
                )
            prio = interleave(y[:d] + b[:-1], a[r:])
            jobs.append((a[r:], y[:d], dict(subtract=negative, priority=prio)))
            for dest, src, options in reversed(jobs) if subtract else jobs:
                nodes.append(addition(take(), n, free, dest, src, **options))
        else:
            for i in reversed(range(d)) if subtract else range(d):
                # Interleave the potential borrowed high extension and the sum.
                # This is just a variable ordering. It assumes no circuit topology.
                relevant = ([b[-1]] + acc) if i == 0 else acc[i - 1 :]
                priority = [y[i]] + interleave(slope, relevant[: len(slope)])
                priority += relevant[len(slope) : len(slope) + extra]
                priority += interleave(b, relevant[len(slope) + extra :])
                nodes.append(
                    addition(
                        take(),
                        n,
                        free,
                        acc,
                        slope,
                        shift=i,
                        control=y[i],
                        subtract=subtract != residual,
                        priority=priority,
                    )
                )
        if not subtract:
            part = acc[g:]
            nodes.append(
                addition(
                    take(), n, free, b, part, signed=residual, priority=interleave(part + y, b)
                )
            )
    lookup(take(), k, n, d, loaded, words, True)
    if residual:
        nodes.append(
            addition(take(), n, data, b, y[:-1] if folded else y, priority=interleave(y, b))
        )
    if folded:
        nodes.append(reflection(take(), n, k))
    v.need(cursor == len(ops), "extra instructions")
    return max(nodes), len(nodes)


def check(folder, expected, *, error_only=False):
    start = perf_counter()
    folder = Path(folder)
    specification(expected)
    cert = v.load(folder / "certificate.json")
    v.need(
        type(cert) is dict
        and set(cert)
        == {
            "format",
            "spec_sha256",
            "offset_bits",
            "intercept_bits",
            "guard_bits",
            "split",
            "residual",
            "folded",
            "recoded",
            "coefficients",
            "error_bound",
            "circuit_sha256",
            "qasm_sha256",
            "synthesis_error",
            "resources",
        }
        and cert["format"] == "qforge/atan-linear/1",
        "wide schema",
    )
    v.need(
        v.canonical(v.load(folder / "spec.json")) == v.canonical(expected)
        and cert["spec_sha256"] == v.digest(expected),
        "specification mismatch",
    )
    error, where = numerical(
        expected["bits"],
        cert["offset_bits"],
        cert["intercept_bits"],
        cert["guard_bits"],
        cert["coefficients"],
        cert["folded"],
    )
    v.need(
        error == v.frac(cert["error_bound"]) and error <= v.frac(expected["tolerance"]),
        "uncertified segment bound",
    )
    v.need(
        type(cert["recoded"]) is bool
        and type(cert["residual"]) is bool
        and type(cert["split"]) is bool
        and not (cert["residual"] and cert["split"]),
        "layout flags",
    )
    if cert["residual"]:
        residual_words(
            expected["bits"],
            cert["offset_bits"],
            cert["intercept_bits"],
            cert["guard_bits"],
            cert["coefficients"],
        )
    result = dict(
        error_bound=str(error), worst_bin_start=where, valid_inputs=2 ** (expected["bits"] - 1) + 1
    )
    if not error_only:
        ir = v.load(folder / "circuit.json")
        v.need(v.digest(ir) == cert["circuit_sha256"], "circuit digest")
        peak, stages = verify_program(expected, ir, cert)
        raw = (folder / "circuit.qasm").read_bytes()
        v.need(
            sha256(raw).hexdigest() == cert["qasm_sha256"]
            and raw.endswith(b"\n")
            and all(c == 10 or 32 <= c < 127 for c in raw),
            "QASM digest or invalid encoding",
        )
        resources = v.parse_assembly(raw.decode("ascii"), ir["qubits"], ir["ops"])
        v.need(v.canonical(resources) == v.canonical(cert["resources"]), "cost mismatch")
        v.need(type(cert["synthesis_error"]) is int and cert["synthesis_error"] == 0, "synthesis")
        result.update(
            columns=1 << (2 * expected["bits"]),
            peak_bdd_nodes=peak,
            arithmetic_stages=stages,
            synthesis_error=0,
            resources=resources,
        )
    result["seconds"] = perf_counter() - start
    return result
