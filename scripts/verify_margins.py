"""Bracket the largest scalar error on each published Q2.23 signed grid.

For each lower endpoint we only need one exact counterexample. For each
upper endpoint we need every input. The estimates printed by the C++ grid
checkers are never used to decide either inequality.
"""

import argparse
import json
import struct
import sys
from fractions import Fraction as F
from hashlib import sha256
from math import factorial
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from qforge.k25 import grid
from scripts import atan_grid

SCALE = 1 << 23
UNITS = 1 << 60
PIN = {
    "asin25": "f93659d31e99871ebfc9ba4368bfd05234fdf84b8992d17f0a6adffb5be0dcfa",
    "atan25": "051b4ab41002a2f639d0d2456faacd2a72e43705f59339ed61bd211f7db9124f",
}


def require(test, message):
    if not test:
        raise ValueError(message)


def pinned(name, folder):
    raw = (folder / "certificate.json").read_bytes()
    require(sha256(raw).hexdigest() == PIN[name], "different certificate")
    cert = json.loads(raw)
    files = {"spec.json": cert["spec_sha256"]}
    if name == "asin25":
        files.update(
            {
                "ops.jsonl": cert["ops_sha256"],
                "grid.txt": cert["grid_sha256"],
                "circuit.qasm": cert["resources"]["qasm_sha256"],
                "baseline.qasm": cert["baseline"]["qasm_sha256"],
            }
        )
    else:
        files.update({"circuit.json": cert["circuit_sha256"], "circuit.qasm": cert["qasm_sha256"]})
    for filename, expected in files.items():
        require(sha256((folder / filename).read_bytes()).hexdigest() == expected, filename)
    return cert


def sine_bounds(t):
    require(0 < t < 1, "witness outside first quadrant")
    # The 14th partial sum ends in the negative degree-27 term.
    lower = sum((-1) ** j * t ** (2 * j + 1) / factorial(2 * j + 1) for j in range(14))
    return lower, lower + t**29 / factorial(29)


def lower_witness(name, x, z, radius):
    """Prove abs(f(x/S) - z/S) > radius by adjacent alternating sums."""
    require(type(x) is int and type(z) is int and isinstance(radius, F), "exact inputs required")
    t, y = F(x, SCALE), F(z, SCALE)
    require(0 < t < 1 and 0 <= radius < 1, "invalid witness")
    if name == "asin25":
        # Increasing sine. Even the nearer edge of the interval misses x/S.
        below = sine_bounds(y - radius)[0] > t
        above = sine_bounds(y + radius)[1] < t
    elif name == "atan25":
        lo = sum((-1) ** j * t ** (2 * j + 1) / (2 * j + 1) for j in range(40))
        hi = lo + t**81 / 81
        below, above = hi < y - radius, lo > y + radius
    else:
        raise ValueError("unknown function")
    require(below or above, "lower endpoint not separated")


def verify(name, folder):
    cert = pinned(name, folder)
    if name == "asin25":
        lower, upper = F(124991020, 10**15), F(124991022, 10**15)
        x = 3932278
        with TemporaryDirectory(ignore_cleanup_errors=True) as tmp:
            out = Path(tmp)
            r = grid.check_grid(folder / "grid.txt", out, radius_units=int(upper * UNITS))
            require(r["positive_le32_sha256"] == cert["positive_le32_sha256"], "arcsine values")
            with (out / "values.bin").open("rb") as values:
                values.seek(4 * x)
                z = struct.unpack("<i", values.read(4))[0]
        count, slack = r["signed_by_oddness"], r["sine_margin_units_2^-60"]
    else:
        lower, upper = F(120303105, 10**15), F(120303107, 10**15)
        x = 3252224
        # This witness is the first code of a positive bin, so its offset is zero.
        require(x % (1 << cert["offset_bits"]) == 0 and cert["folded"], "not a folded bin start")
        intercept = cert["coefficients"][x >> cert["offset_bits"]][0]
        require(0 <= intercept < 1 << (24 + cert["intercept_bits"]), "signed intercept")
        z = intercept >> cert["intercept_bits"]
        r = atan_grid.verify(ROOT / "examples/atan25.json", folder, tighter=upper)
        count, slack = r["signed_inputs"], r["minimum_residual_units_2^-60"]
    lower_witness(name, x, z, lower)
    tested = r["tested_radius_units_2^-60"]
    require(count == 2 * SCALE + 1 and slack > 0, "grid coverage or margin")
    require(lower < F(tested, UNITS) <= upper <= F(cert["error_bound"]), "upper endpoint")
    return dict(
        certificate_sha256=PIN[name],
        signed_inputs=count,
        witness=dict(input_code=x, increment_code=z),
        lower_exclusive_radians=str(lower),
        upper_inclusive_radians=str(upper),
        tested_radius_units_2_to_minus_60=tested,
        minimum_residual_units_2_to_minus_60=slack,
    )


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--atan-bundle", type=Path, default=ROOT / "certificates/atan25")
    p.add_argument("--compare", type=Path)
    args = p.parse_args()
    result = {
        "asin25": verify("asin25", ROOT / "certificates/asin25"),
        "atan25": verify("atan25", args.atan_bundle),
    }
    if args.compare:
        require(result == json.loads(args.compare.read_bytes()), "margin record changed")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
