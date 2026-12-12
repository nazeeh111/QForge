"""Check all 16,777,217 atan increments without importing any QForge module."""

import argparse
import hashlib
import json
import os
import subprocess
import time
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory


def distinct(items):
    result = dict(items)
    if len(result) != len(items):
        raise ValueError("duplicate field")
    return result


def verify(spec, folder, replay=False, *, tighter=None):
    start = time.perf_counter()
    s = json.loads(spec.read_bytes(), object_pairs_hook=distinct)
    c = json.loads((folder / "certificate.json").read_bytes(), object_pairs_hook=distinct)
    canonical = (json.dumps(s, sort_keys=True, separators=(",", ":")) + "\n").encode("ascii")
    if (
        s["function"] != "atan"
        or s["bits"] != 25
        or s["domain"] != ["-1", "1"]
        or c["format"] != "qforge/atan-linear/1"
        or hashlib.sha256(canonical).hexdigest() != c["spec_sha256"]
        or (folder / "spec.json").read_bytes() != canonical
    ):
        raise ValueError("wrong certificate or external specification")
    radius = Fraction(c["error_bound"])
    if not 0 <= radius <= Fraction(s["tolerance"]) <= Fraction(1, 8000000):
        raise ValueError("tolerance")
    if tighter is not None:
        if not isinstance(tighter, Fraction) or not 0 <= tighter <= radius:
            raise ValueError("invalid test radius")
        radius = tighter
    params = [c[x] for x in ("offset_bits", "intercept_bits", "guard_bits")]
    if any(type(x) is not int for x in params):
        raise ValueError("parameter types")
    if type(c["folded"]) is not bool or len(c["coefficients"]) != 1 << (
        25 - params[0] - int(c["folded"])
    ):
        raise ValueError("coefficient count")
    data = [" ".join(map(str, [*params, int(radius * (1 << 60)), int(c["folded"])]))]
    for a, b in c["coefficients"]:
        if type(a) is not int or type(b) is not int:
            raise ValueError("noninteger coefficient")
        data.append(f"{a} {b}")
    if replay:
        raw = (folder / "circuit.json").read_bytes()
        ir = json.loads(raw, object_pairs_hook=distinct)
        if hashlib.sha256(raw).hexdigest() != c["circuit_sha256"] or not ir["ops"]:
            raise ValueError("circuit digest or missing gates")
        data.append(f"{ir['qubits']} {len(ir['ops'])}")
        for op in ir["ops"]:
            if op[0] not in ("x", "cx", "ccx", "and", "unand", "r0", "r1") or any(
                type(x) is not int for x in op[1:]
            ):
                raise ValueError("malformed instruction")
            data.append(" ".join(map(str, op)))
    else:
        data.append("50 0")
    with TemporaryDirectory(prefix="qforge-atan-", ignore_cleanup_errors=True) as tmp:
        exe = Path(tmp) / "grid"
        source = Path(__file__).resolve().with_suffix(".cpp")
        subprocess.run(
            [
                os.environ.get("CXX", "c++"),
                "-std=c++17",
                "-O3",
                "-Wall",
                "-Wextra",
                source,
                "-o",
                exe,
            ],
            check=True,
        )
        grid = json.loads(subprocess.check_output([exe], input=("\n".join(data) + "\n").encode()))
    if grid["tested_radius_units_2^-60"] != int(radius * (1 << 60)):
        raise ValueError("different test radius")
    return dict(
        **grid,
        error_bound=str(radius),
        spec_sha256=c["spec_sha256"],
        circuit_sha256=c["circuit_sha256"] if replay else None,
        seconds_including_build=time.perf_counter() - start,
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("spec", type=Path)
    p.add_argument("folder", type=Path)
    p.add_argument(
        "--replay", action="store_true", help="also test the entire IR for every valid x"
    )
    args = p.parse_args()
    print(json.dumps(verify(args.spec, args.folder, args.replay), indent=2))
