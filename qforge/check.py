"""Independent QForge verifier. The released asin grid also needs a C++17 compiler.

Run this file in isolation. No synthesis, numerical proposal code, simulator
or code from the certificate is imported. Every accepted scalar is a rational.
"""

import argparse
import json
import re
import subprocess
import sys
import time
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from pathlib import Path


class Rejected(ValueError):
    """A malformed input, unverifiable claim or false certificate."""


def need(test, why):
    if not test:
        raise Rejected(why)


def unique(pairs):
    result = {}
    for key, value in pairs:
        need(key not in result, f"duplicate key {key}")
        result[key] = value
    return result


def load(path):
    def invalid(x):
        raise Rejected(f"use an integer or quoted rational, got {x}")

    return json.loads(
        Path(path).read_text(encoding="utf8"),
        object_pairs_hook=unique,
        parse_float=invalid,
        parse_constant=invalid,
    )


def canonical(obj):
    return (json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n").encode()


def digest(obj):
    return sha256(canonical(obj)).hexdigest()


def frac(x):
    need(type(x) in (str, int) and len(str(x)) <= 80, "expected short rational")
    # Disallow unbounded exponents before constructing a Fraction.
    need(
        re.fullmatch(r"[+-]?(?:\d+/\d+|\d+(?:\.\d*)?(?:[eE][+-]?\d{1,2})?)", str(x), re.ASCII),
        "invalid rational",
    )
    return F(x)


def full_domain(domain):
    return (
        type(domain) is list and len(domain) == 2 and frac(domain[0]) == -1 and frac(domain[1]) == 1
    )


def signed(x, k):
    return x - (1 << k) if x >= 1 << (k - 1) else x


def specification(s):
    need(type(s) is dict, "spec must be an object")
    fields = {
        "function",
        "domain",
        "bits",
        "tolerance",
        "workspace",
        "model",
        "budget",
        "objective",
    }
    f = s.get("function")
    need(f in ("asin", "atan", "sin", "cos", "sqrt", "poly"), "unsupported function")
    if f == "poly":
        fields.add("coefficients")
        coeffs = s.get("coefficients")
        need(type(coeffs) is list and 1 <= len(coeffs) <= 17, "degree must be 0..16")
        for c in coeffs:
            frac(c)
    need(set(s) == fields, f"missing or extra fields {sorted(fields ^ set(s))}")
    for key, a, b in [("bits", 3, 10), ("workspace", 0, 128), ("budget", 1, 4096)]:
        need(type(s[key]) is int and a <= s[key] <= b, f"{key} must be in {a}..{b}")
    need(s["model"] in ("unitary", "adaptive"), "invalid gate model")
    need(s["objective"] in ("t", "gates", "space"), "invalid objective")
    tolerance = frac(s["tolerance"])
    need(0 <= tolerance <= 2, "invalid tolerance")
    dom = s["domain"]
    need(type(dom) is list and len(dom) == 2, "expected [lower,upper]")
    lo, hi = map(frac, dom)
    need((-1 if f != "sqrt" else 0) <= lo <= hi <= 1, "domain outside supported interval")
    scale = 1 << (s["bits"] - 2)
    first = -int((-lo * scale) // 1)
    last = int((hi * scale) // 1)
    need(first <= last, "domain contains no representable input")
    return range(first, last + 1)


@lru_cache(maxsize=65536)
def trig(a, cosine=False):
    """Sine/cosine enclosure on [-2,2], with two adjacent partial sums."""
    need(abs(a) <= 2, "series range")
    t = F(1) if cosine else a
    total = t
    for j in range(1, 14):
        n = 2 * j + (0 if cosine else 1)
        t *= -a * a / (n * (n - 1))
        prev, total = total, total + t
    return min(prev, total), max(prev, total)


def compare_angle(f, x, a, lower):
    # A positive lower angle must be on the increasing branch. An
    # upper angle at least pi/2 automatically contains either inverse.
    if a < 0:
        return lower
    lo, hi = half_pi()
    if lower and a > lo:
        return False
    if not lower and a >= hi:
        return True
    sl, sh = trig(a)
    if f == "atan":
        cl, ch = trig(a, True)
        return sh <= x * cl if lower else sl >= x * ch
    return sh <= x if lower else sl >= x


@lru_cache(maxsize=1)
def half_pi():
    def arc(q):
        partial = sum(F((-1) ** j, (2 * j + 1) * q ** (2 * j + 1)) for j in range(16))
        return partial, partial + F(1, 33 * q**33)

    a, b = arc(5)
    c, d = arc(239)
    return 8 * a - 2 * d, 8 * b - 2 * c


def contains(s, x, z, error):
    f = s["function"]
    if f in ("asin", "atan"):
        if x < 0:
            x, z = -x, -z
        return compare_angle(f, x, z - error, True) and compare_angle(f, x, z + error, False)
    lo, hi = z - error, z + error
    if f == "sqrt":
        return hi >= 0 and max(0, lo) ** 2 <= x <= hi**2
    if f == "poly":
        value = F(0)
        for c in reversed(s["coefficients"]):
            value = value * x + frac(c)
        return lo <= value <= hi
    l, h = trig(x, f == "cos")
    return lo <= l and h <= hi


def numerical(s, table, bound):
    inputs = specification(s)
    k = s["bits"]
    scale = 1 << (k - 2)
    need(type(table) is list and len(table) == 1 << k, "table dimensions")
    need(all(type(z) is int and 0 <= z < 1 << k for z in table), "non-word table entry")
    e = frac(bound)
    need(0 <= e <= frac(s["tolerance"]), "error exceeds requested tolerance")
    for u in inputs:
        z = signed(table[u % (1 << k)], k)
        need(contains(s, F(u, scale), F(z, scale), e), f"unproved error at signed input {u}")
    return len(inputs)


def bitplane(bit, full):
    r = 1 << bit
    return (full // ((1 << r) + 1)) << r


def verify_map(k, n, ops, table, model):
    """Exhaustively execute 4^k columns in parallel using Python integers.

    RCCX0 and its adjoint have sign exponents abc and ab(1-c). A clean AND
    and its measured inverse are partial isometries on their guarded inputs.
    The two normalized measurement branches coincide, including their sign.
    """
    size = 1 << (2 * k)
    full = (1 << size) - 1
    initial = [bitplane(i, full) for i in range(2 * k)] + [0] * (n - 2 * k)
    q = initial.copy()
    phase = 0
    for index, op in enumerate(ops):
        need(type(op) is list and op and type(op[0]) is str, "bad gate")
        g, *w = op
        need(g in ("x", "cx", "r0", "r1", "ccx", "and", "unand"), f"unknown op {g}")
        need(len(w) == {"x": 1, "cx": 2}.get(g, 3), "bad arity")
        need(
            all(type(i) is int and 0 <= i < n for i in w) and len(set(w)) == len(w),
            "aliased or out-of-range gate",
        )
        dest = w[-1]
        if g == "x":
            q[dest] ^= full
        elif g == "cx":
            q[dest] ^= q[w[0]]
        else:
            product = q[w[0]] & q[w[1]]
            if g == "r0":
                phase ^= product & q[dest]
            elif g == "r1":
                phase ^= product & (full ^ q[dest])
            elif g == "and":
                need(q[dest] == 0, f"unclean temporary AND at {index}")
            elif g == "unand":
                need(
                    model == "adaptive" and q[dest] == product,
                    f"invalid measurement uncompute at {index}",
                )
            q[dest] ^= product
    need(phase == 0, "nonzero relative sign")
    need(q[k:] == initial[k:], "input or workspace changed")
    # Lane b + (x<<k) must hold b + table[x], modulo 2^k. Form each
    # output plane by concatenating cyclically shifted bit patterns of b.
    period = 1 << k
    mask = (1 << period) - 1
    for j in range(k):
        pat = bitplane(j, mask)
        blocks = [
            ((pat >> z) | ((pat << (period - z)) & mask)).to_bytes(period // 8, "little")
            for z in table
        ]
        expected = int.from_bytes(b"".join(blocks), "little")
        need(q[j] == expected, f"wrong output bit {j}")
    return size


# Exact arithmetic in Z[w], w=exp(i*pi/4). Each H contributes a common
# denominator sqrt(2), so all amplitudes use four signed integers.
ZERO = (0, 0, 0, 0)
ONE = (1, 0, 0, 0)


def rotate(v, n):
    for _ in range(n % 8):
        v = (-v[3], v[0], v[1], v[2])
    return v


def plus(a, b):
    return tuple(x + y for x, y in zip(a, b))


@lru_cache(maxsize=128)
def exact_block(macro, gates):
    """Compare local matrices on every allowed column, normalized exactly."""
    n = {"x": 1, "cx": 2}.get(macro, 3)
    if macro == "unand":
        # H followed by outcome m gives (-1)^(m*ab)/sqrt(2). The CZ
        # correction removes this sign and the conditional X resets t.
        need(
            gates == (("h", 2), ("measure", 2), ("if_cz", 0, 1), ("if_x", 2)),
            "invalid measurement or feedforward",
        )
        return
    for column in range(1 << n):
        if macro == "and" and column & 4:
            continue
        v = [ZERO] * (1 << n)
        v[column] = ONE
        factor = ONE
        for op, *wires in gates:
            target = 1 << wires[-1]
            if op == "h":
                factor = plus(rotate(factor, 1), rotate(factor, -1))
            for i in range(1 << n):
                if i & target:
                    continue
                j = i | target
                if op == "h":
                    v[i], v[j] = plus(v[i], v[j]), plus(v[i], rotate(v[j], 4))
                elif op in ("cx", "x"):
                    if op == "x" or i & (1 << wires[0]):
                        v[i], v[j] = v[j], v[i]
                else:
                    need(op in ("s", "sdg", "t", "tdg", "z"), "illegal unitary")
                    v[j] = rotate(v[j], {"s": 2, "sdg": -2, "t": 1, "tdg": -1, "z": 4}[op])
        pred = (column & ((1 << (n - 1)) - 1)) == (1 << (n - 1)) - 1
        row = column ^ (int(pred) << (n - 1))
        if pred and ((macro == "r0" and column & 4) or (macro == "r1" and not column & 4)):
            factor = rotate(factor, 4)
        target = [ZERO] * (1 << n)
        target[row] = factor
        need(v == target, f"Clifford+T expansion disagrees with {macro} column {column}")


def resources(n, gates):
    """Wire-conflict ASAP schedule. A single serial classical outcome register."""
    when = [0] * (n + 1)
    t_when = [0] * (n + 1)
    counts = Counter()
    for name, *w in gates:
        if name == "measure" or name.startswith("if_"):
            w.append(n)
        counts[name] += 1
        end = max(when[i] for i in w) + 1
        t_end = max(t_when[i] for i in w) + int(name in ("t", "tdg"))
        for wire in w:
            when[wire], t_when[wire] = end, t_end
    return dict(
        logical_qubits=n,
        t=counts["t"] + counts["tdg"],
        depth=max(when),
        t_depth=max(t_when),
        gates=sum(counts.values()),
        counts=dict(counts),
        measurements=counts["measure"],
        feedforward=counts["if_cz"] + counts["if_x"],
    )


def parse_assembly(text, n, ops):
    lines = text.splitlines()
    header = ["OPENQASM 3.0;", 'include "stdgates.inc";', f"qubit[{n}] q;"]
    if any(op[0] == "unand" for op in ops):
        header.append("bit[1] m;")
    need(lines[: len(header)] == header, "assembly declarations")
    offset = len(header)
    gates = []
    for index, (macro, *wires) in enumerate(ops):
        need(offset < len(lines) and lines[offset] == f"// {index}", "missing gate boundary")
        offset += 1
        block = []
        while offset < len(lines) and not lines[offset].startswith("//"):
            line = lines[offset]
            offset += 1
            conditional = line.startswith("if (m == 1) { ")
            if conditional:
                need(line.endswith(" }"), "incomplete conditional")
                line = line[len("if (m == 1) { ") : -2]
            m = re.fullmatch(
                r"(h|x|t|tdg|s|sdg|z|cx|cz|m\[0\] = measure) "
                r"q\[([0-9]+)\](?:, q\[([0-9]+)\])?;",
                line,
            )
            need(m is not None, "assembly outside the checked language")
            op = "measure" if m[1] == "m[0] = measure" else m[1]
            if conditional:
                need(op in ("cz", "x"), "unsupported conditional")
                op = "if_" + op
            args = tuple(int(i) for i in m.groups()[1:] if i is not None)
            need(
                len(args) == (2 if op in ("cx", "if_cz") else 1)
                and len(set(args)) == len(args)
                and all(i in wires for i in args),
                "unexpected gate footprint",
            )
            need(
                all(str(int(i)) == i for i in m.groups()[1:] if i is not None), "noncanonical index"
            )
            block.append((op, *(wires.index(i) for i in args)))
            gates.append((op, *args))
        need(0 < len(block) <= 32, "local block size")
        exact_block(macro, tuple(block))
    need(offset == len(lines), "trailing instructions")
    return resources(n, gates)


def check(folder, expected, *, error_only=False):
    if isinstance(expected, dict) and type(expected.get("bits")) is int and expected["bits"] > 10:
        if expected.get("function") == "asin":
            if not __package__:
                sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
            from qforge.k25 import checker

            return checker.check(folder, expected, error_only=error_only)
        if __package__:
            from . import widecheck
        else:
            sys.path.insert(0, str(Path(__file__).resolve().parent))
            import widecheck
        return widecheck.check(folder, expected, error_only=error_only)
    start = time.perf_counter()
    folder = Path(folder)
    cert = load(folder / "certificate.json")
    need(
        set(cert)
        == {
            "format",
            "spec_sha256",
            "circuit_sha256",
            "qasm_sha256",
            "table",
            "error_bound",
            "synthesis_error",
            "resources",
        }
        and cert["format"] == "qforge/1",
        "certificate schema",
    )
    spec = load(folder / "spec.json")
    need(
        canonical(spec) == canonical(expected) and cert["spec_sha256"] == digest(expected),
        "different specification",
    )
    inputs = numerical(expected, cert["table"], cert["error_bound"])
    result = dict(valid_inputs=inputs, error_bound=cert["error_bound"])
    if not error_only:
        ir = load(folder / "circuit.json")
        need(
            set(ir) == {"qubits", "ops"} and digest(ir) == cert["circuit_sha256"], "circuit digest"
        )
        k = spec["bits"]
        n = ir["qubits"]
        need(type(n) is int and 2 * k <= n <= 2 * k + spec["workspace"], "workspace limit")
        need(type(ir["ops"]) is list, "circuit body")
        result["columns"] = verify_map(k, n, ir["ops"], cert["table"], spec["model"])
        raw = (folder / "circuit.qasm").read_bytes()
        need(
            raw.isascii()
            and b"\r" not in raw
            and raw.endswith(b"\n")
            and all(c == 10 or 32 <= c < 127 for c in raw),
            "invalid assembly bytes",
        )
        need(sha256(raw).hexdigest() == cert["qasm_sha256"], "assembly digest")
        costs = parse_assembly(raw.decode("ascii"), n, ir["ops"])
        need(canonical(costs) == canonical(cert["resources"]), "resource mismatch")
        need(canonical(cert["synthesis_error"]) == b"0\n", "synthesis error")
        result.update(resources=costs, synthesis_error=0)
    result["seconds"] = time.perf_counter() - start
    return result


def main(argv=None):
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("spec", type=Path, help="independently supplied input JSON")
    p.add_argument("directory", type=Path)
    p.add_argument("--error-only", action="store_true", help="verify only the scalar approximation")
    a = p.parse_args(argv)
    try:
        print(json.dumps(check(a.directory, load(a.spec), error_only=a.error_only), indent=2))
    except (
        OSError,
        subprocess.SubprocessError,
        ValueError,
        TypeError,
        KeyError,
        IndexError,
        ArithmeticError,
        RecursionError,
    ) as e:
        print(f"REJECTED {e}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
