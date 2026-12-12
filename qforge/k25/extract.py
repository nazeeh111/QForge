"""Produce the exact released gate stream from pinned Lean definitions.

The --slice mode avoids mathlib for a fast data export. Compare its bytes against
the full module export, which requires a successful build of the solution.
"""

import argparse
import re
import subprocess
from hashlib import sha256
from pathlib import Path

PIN = "a88de8ff65d78af564b2373088ca369dc95f6547"
MODULE = "QuantumComputationDiscoveries.Primitives.Arcsin"
ROOT = Path(__file__).resolve().parent
HASHES = {
    "lean-toolchain": "ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c",
    "lake-manifest.json": "64577d65890670bcf948b17a53fc2087d7416004413c461622f7fe46ca0ff503",
    "QuantumComputationSpecs/Primitives/Arcsin.lean": "40d0ce83f1a0231554aa9930f4b65836bf478d8c3d2d8218ce2180cd66ef48ff",
    "QuantumComputationSpecs/ChallengeJsons/Primitives/ArcsinK25ConstCost.json": "a6d6d9406bf452bd7301734b084f03e3c3f710912b2b4bad0196fd9294072baa",
}


def validate(repo):
    def git(*args):
        return subprocess.check_output(["git", *args], cwd=repo, text=True).strip()

    if git("rev-parse", "HEAD") != PIN or git("status", "--porcelain", "--untracked-files=no"):
        raise ValueError("expected a clean discoveries checkout at " + PIN)
    if git("ls-files", "--others", "--exclude-standard", "--", "*.lean", "lakefile.toml"):
        raise ValueError("unexpected Lean source outside the pinned release")
    for file, digest in HASHES.items():
        if sha256((repo / file).read_bytes()).hexdigest() != digest:
            raise ValueError("incorrect source " + file)
    return repo / MODULE.replace(".", "/") / "Solution"


def data_slice(src):
    def lines(file, first, last):
        return (src / (file + ".lean")).read_text().splitlines(keepends=True)[first - 1 : last]

    chunks = ["set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n"]
    for first, last in [(30, 51), (290, 303), (2765, 2767)]:
        chunks.extend(lines("StageEval", first, last))
    for file in ["StageTablesA", "StageTablesB"]:
        for decl in re.split(
            r"(?m)(?=^(?:def |abbrev |theorem |end |inductive |structure ))",
            (src / (file + ".lean")).read_text(),
        ):
            if re.match(
                r"def (?:\w+ : List (?:\(List )?Op102|(?:b_lo4_w|s5_2PreControls|s1BTargets|s1YTargets) :)",
                decl,
            ):
                chunks.append(decl)
    for first, last in [(565, 566), (4022, 4030), (4043, 4043)]:
        chunks.extend(lines("StageCircuitB", first, last))
    return "".join(chunks)


def export(repo, out, sliced):
    src = validate(repo)
    out.mkdir(parents=True, exist_ok=True)
    prefix = (
        data_slice(src)
        if sliced
        else (f"import {MODULE}\nopen QuantumComputation.Specs.ArcsinImpl\n")
    )
    runner = out / ("DataOnly.lean" if sliced else "FromProof.lean")
    runner.write_text(prefix + "\n" + (ROOT / "Emit.lean").read_text())
    command = ([] if sliced else ["lake", "env"]) + ["lean", "--run", str(runner)]
    proc = subprocess.run(command, cwd=repo, stdout=subprocess.PIPE)
    if proc.returncode or not proc.stdout.startswith(b"["):
        raise RuntimeError(proc.stdout[:1500].decode(errors="replace"))
    name = "sliced.jsonl" if sliced else "full.jsonl"
    (out / name).write_bytes(proc.stdout)
    print(name, len(proc.stdout.splitlines()), sha256(proc.stdout).hexdigest())


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("repo", type=Path)
    p.add_argument("out", type=Path)
    p.add_argument("--slice", action="store_true")
    args = p.parse_args()
    export(args.repo.resolve(), args.out.resolve(), args.slice)
