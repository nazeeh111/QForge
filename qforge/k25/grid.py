"""Transfer the integer coefficients, check the pi bracket and run the full grid."""

import argparse
import json
import os
import re
import subprocess
import time
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path

from .extract import ROOT, validate


def bracket():
    # Machin's identity for pi/2. Use adjacent alternating partial sums.
    def atan(q):
        s = sum(F((-1) ** j, (2 * j + 1) * q ** (2 * j + 1)) for j in range(16))
        return s, s + F(1, 33 * q**33)

    a, b = atan(5)
    c, d = atan(239)
    lo = (8 * a - 2 * d) * 2**60
    hi = (8 * b - 2 * c) * 2**60
    lower = int(re.search(r"halfPiLo = (\d+)LL", (ROOT / "grid.cpp").read_text())[1])
    if not lower < lo < hi < lower + 1:
        raise ValueError(f"pi/2 enclosure must start at {int(lo)}")


def extract(src, out):
    tables = (src / "PolyTables.lean").read_text()
    body = tables.split("def sq9Words", 1)[1].split(":= [", 1)[1].split("]", 1)[0]
    words = list(map(int, re.findall(r"\d+", body)))
    if len(words) != 9:
        raise ValueError("bad square dimensions")
    with (out / "grid.txt").open("w") as f:
        for x in range(512):
            print(sum(((word >> x) & 1) << j for j, word in enumerate(words)), file=f)
        for line in re.findall(r"⟨([\d, ]+)⟩", tables):
            left, right, shift, steps, base, k, l, rot, _ = map(int, line.split(","))
            if right - left != steps << shift:
                raise ValueError("discontinuous leaf")
            print(left, right, base, k, l, rot, file=f)


def check_grid(data, out, *, radius_units=None):
    if radius_units is not None and (
        type(radius_units) is not int or not 0 <= radius_units <= (1 << 60) // 8_000_000
    ):
        raise ValueError("invalid test radius")
    bracket()
    exe = out / "grid"
    subprocess.run(
        [
            os.environ.get("CXX", "c++"),
            "-std=c++17",
            "-O3",
            "-Wall",
            "-Wextra",
            str(ROOT / "grid.cpp"),
            "-o",
            str(exe),
        ],
        check=True,
    )
    start = time.perf_counter()
    grid = out / "values.bin"
    args = [exe, data, grid]
    if radius_units is not None:
        args.append(str(radius_units))
    report = json.loads(subprocess.check_output(args))
    if radius_units is not None and report["tested_radius_units_2^-60"] != radius_units:
        raise ValueError("different test radius")
    report["seconds"] = time.perf_counter() - start
    report["positive_le32_sha256"] = sha256(grid.read_bytes()).hexdigest()
    return report


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("repo", type=Path)
    p.add_argument("out", type=Path)
    args = p.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    extract(validate(args.repo), out)
    report = check_grid(out / "grid.txt", out)
    print(json.dumps(report, indent=2))
    (out / "grid.json").write_text(json.dumps(report, indent=2) + "\n")
