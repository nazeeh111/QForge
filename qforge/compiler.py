"""Finite search with exact polynomial windows. Only checked replays authorize output."""

import math
import random
from fractions import Fraction
from hashlib import sha256
from pathlib import Path

from . import check, lower
from .circuit import synthesize


class Exhausted(ValueError):
    def __init__(self, attempts):
        self.attempts = attempts
        super().__init__(f"no checked candidate in {len(attempts)} trials")


def values(s):
    inputs = check.specification(s)
    k = s["bits"]
    scale = 1 << (k - 2)
    f = s["function"]
    if f == "poly":
        c = list(map(check.frac, s["coefficients"]))

        def evaluate(u):
            return sum(a * Fraction(u, scale) ** j for j, a in enumerate(c))
    else:
        fun = {
            "asin": math.asin,
            "atan": math.atan,
            "sin": math.sin,
            "cos": math.cos,
            "sqrt": math.sqrt,
        }[f]

        def evaluate(u):
            return fun(u / scale)

    return {u: evaluate(u) * scale for u in inputs}


def fit(s, targets, p, drop, slope, bias, polarity=0):
    """Quantize a minimax constant per interval after peeling off slope*x.

    Intersect *all* per-input windows in the bin, including the representable
    signed range. A zero residual costs no lookup, even for a partial bin.
    """
    k = s["bits"]
    radius = check.frac(s["tolerance"]) * (1 << (k - 2))
    if s["function"] == "poly":
        # Keep clipped integer endpoints rational too. A float conversion
        # here can admit the wrong side of a half-step, even with no padding.
        stride, padding = Fraction(1 << p), 0
    else:
        radius, stride, padding = float(radius), 1 << p, 1e-12
    half = 1 << (k - 1)
    bins = {}
    for x, y in targets.items():
        a = (x % (2 * half)) >> drop
        center = y - slope * x
        left = max(-half - slope * x, center - radius) / stride
        right = min(half - 1 - slope * x, center + radius) / stride
        if a in bins:
            l, r = bins[a]
            left, right = max(l, left), min(r, right)
        bins[a] = (left, right)
    addr = {}
    selected = {}
    modulus = 1 << (k - p)
    for i in sorted(bins, key=lambda key: key ^ polarity):
        l, r = bins[i]
        a, b = math.ceil(l - padding), math.floor(r + padding)
        if a > b:
            raise ValueError("accuracy")
        v = min(b, max(a, round((l + r) / 2)))
        if bias == "sparse":
            # Prefer zero and trailing zeros, then smaller magnitude.
            for j in range(k - p, -1, -1):
                step = 1 << j
                low = -(-a // step)
                high = b // step
                if low <= high:
                    v = min(high, max(low, 0)) * step
                    break
        elif bias == "compress":
            # Interpolate in the same subset order as synthesis. If a word
            # already agrees with the partial polynomial, it costs no term.
            key = i ^ polarity
            pred = 0
            if key:
                j = (key - 1) & key
                while True:
                    pred ^= selected.get(j, 0)
                    if not j:
                        break
                    j = (j - 1) & key

            def price(candidate):
                term = (candidate % modulus) ^ pred
                return (term != 0, term.bit_count(), abs(candidate - v), candidate)

            v = min(range(a, b + 1), key=price)
            selected[key] = (v % modulus) ^ pred
        addr[i] = v % modulus
    return addr


def plans(s, family):
    k = s["bits"]
    # Seeded independently of function, tolerance and domain. All attempts,
    # including infeasible ones, draw one slot from the same budget.
    rng = random.Random(0x51464F52 + k)
    if family not in ("joint", "template", "minterm"):
        raise ValueError("unknown search family")
    seen = set()
    trial = 0
    while len(seen) < s["budget"]:
        t = trial
        trial += 1
        if t == 0 and (s["workspace"] < k or s["objective"] == "space"):
            conf = (0, 0, 0, "minterm", tuple(range(k)), False, 0, "serial", "nearest")
            seen.add(conf)
            yield conf
            trial = 1
            continue
        if t < 24:
            p, drop = ((0, 0), (1, 0), (0, 1), (1, 1), (2, 1), (0, 2))[t // 4]
            slope = 1 if family == "joint" and t % 2 else 0
            mode = "interpolate"
            share = True
            rev = (t % 4) >= 2
            polarity = 0 if family == "joint" or t % 2 == 0 else (1 << (k - drop)) - 1
            adder = "carry" if rev and s["model"] == "adaptive" else "ripple"
            bias = "sparse" if t % 4 >= 2 else "nearest"
            order = list(range(k - drop))[:: (-1 if rev else 1)]
        elif t < 40:
            p, drop = ((0, 0), (1, 0), (0, 1), (1, 1))[(t - 24) // 4]
            slope = 1 if family == "joint" and t % 2 else 0
            mode, share, bias = "interpolate", True, "compress"
            polarity = (1 << (k - drop)) - 1 if t % 4 >= 2 else 0
            adder = "carry" if t % 4 >= 2 and s["model"] == "adaptive" else "ripple"
            order = list(reversed(range(k - drop))) if t % 2 else list(range(k - drop))
        else:
            p = rng.choice([0, 0, 1, 1, 2, rng.randrange(k)])
            drop = rng.choice([0, 0, 1, 1, 2, rng.randrange(k)])
            slope = rng.choice([0, 1, 1, -1]) if family == "joint" else 0
            mode = rng.choice(["interpolate", "interpolate", "zero"])
            polarity = rng.randrange(1 << (k - drop))
            adder = rng.choice(["ripple", "carry"])
            share = rng.random() < 0.90
            bias = (
                rng.choice(["sparse", "nearest", "compress"])
                if mode == "interpolate"
                else "nearest"
            )
            order = list(range(k - drop))
            rng.shuffle(order)
        if family == "minterm":
            mode, polarity, share = "minterm", 0, False
            if bias == "compress":
                bias = "nearest"
        conf = (p, drop, polarity, mode, tuple(order), share, slope, adder, bias)
        if conf in seen:
            if trial > 100 * s["budget"] + 1000:
                break
            continue
        seen.add(conf)
        yield conf


def score(s, costs):
    by = {
        "t": ("t", "gates", "logical_qubits", "depth"),
        "space": ("logical_qubits", "t", "gates", "depth"),
        "gates": ("gates", "t", "logical_qubits", "depth"),
    }
    return tuple(costs[j] for j in by[s["objective"]])


def bound(s, targets, table):
    k = s["bits"]
    dev = max(abs(check.signed(table[x % (1 << k)], k) - value) for x, value in targets.items()) / (
        1 << (k - 2)
    )
    e = check.frac(s["tolerance"])
    result = str(min(e, Fraction(math.ceil(dev * 2**40) + 1, 2**40)))
    # A valid short exponent such as 1e-99 expands past the checker’s
    # 80-character limit. Preserve the original spelling in this case.
    return result if len(result) <= 80 else str(s["tolerance"])


def certify(s, ir, table, error, costs):
    k, n, ops = s["bits"], ir["qubits"], ir["ops"]
    check.numerical(s, table, error)
    check.verify_map(k, n, ops, table, s["model"])
    text = lower.qasm(n, ops)
    if check.parse_assembly(text, n, ops) != costs:
        raise check.Rejected("resource disagreement")
    cert = dict(
        format="qforge/1",
        spec_sha256=check.digest(s),
        circuit_sha256=check.digest(ir),
        qasm_sha256=sha256(text.encode()).hexdigest(),
        table=table,
        error_bound=error,
        synthesis_error=0,
        resources=costs,
    )
    return {
        "spec.json": check.canonical(s),
        "certificate.json": check.canonical(cert),
        "circuit.json": check.canonical(ir),
        "circuit.qasm": text.encode(),
    }


def search(s, family="joint"):
    targets = values(s)
    trials = []
    ranked = []
    for settings in plans(s, family):
        p, drop, pol, mode, order, share, slope, adder, bias = settings
        trial = dict(
            precision_drop=p,
            address_drop=drop,
            polarity=pol,
            lookup=mode,
            order=order,
            share=share,
            slope=slope,
            adder=adder,
            rounding=bias,
        )
        trials.append(trial)
        try:
            address = fit(s, targets, p, drop, slope, bias, pol)
            ir, table = synthesize(s, settings[:-1], address)
        except ValueError as e:
            trial["status"] = str(e)
            continue
        resources = lower.count(ir["qubits"], ir["ops"])
        trial.update(status="estimated", cost=resources)
        ranked.append((score(s, resources), len(trials) - 1, settings))
    # Proof attempts are ordered by actual expanded cost. A rejected best
    # candidate cannot suppress a slower, certifiable one.
    for _, idx, settings in sorted(ranked):
        trial = trials[idx]
        p, drop, pol, _, _, _, slope, _, bias = settings
        ir, table = synthesize(s, settings[:-1], fit(s, targets, p, drop, slope, bias, pol))
        try:
            files = certify(s, ir, table, bound(s, targets, table), trial["cost"])
        except check.Rejected as e:
            trial.update(status="rejected", reason=str(e))
            continue
        trial["status"] = "checked"
        files["search.json"] = check.canonical(dict(family=family, selected=idx, trials=trials))
        return files
    raise Exhausted(trials)


def compile_to(s, out, family="joint", *, discoveries=None):
    """Write a new, previously absent bundle and verify its on-disk bytes."""
    if isinstance(s, dict) and s.get("bits") == 25 and s.get("function") == "asin":
        if family != "joint" or discoveries is None:
            raise ValueError("25-bit asin requires --family joint and --discoveries CHECKOUT")
        from .k25.compiler import compile_release

        return compile_release(s, Path(out), Path(discoveries))
    if discoveries is not None:
        raise ValueError("--discoveries only applies to 25-bit asin")
    if isinstance(s, dict) and type(s.get("bits")) is int and s["bits"] > 10:
        if family != "joint":
            raise ValueError("segmented arithmetic only supports joint search")
        from . import linear

        return linear.compile_to(s, out)
    out = Path(out)
    if out.exists():
        raise ValueError(f"output already exists: {out}")
    files = search(s, family)
    out.parent.mkdir(parents=True, exist_ok=True)
    # Exclusive creation avoids replacement races. Write the certificate
    # last, then re-read the actual files, including the QASM.
    out.mkdir()
    for name in sorted(files, key=lambda key: key == "certificate.json"):
        with (out / name).open("xb") as stream:
            stream.write(files[name])
    return check.check(out, s)
