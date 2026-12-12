"""Validate the locked Lean dependencies and the transitive axiom reports."""

import json
import re
import subprocess
import sys
from pathlib import Path

from qforge.k25.extract import PIN, validate

SPEC = "QuantumComputation.Specs."
IMPL = SPEC + "ArcsinImpl."
NAMES = {
    SPEC + "arcsin_correctness",
    SPEC + "arcsin_k25_const_cost",
    IMPL + "exec_fullK25Ops",
    SPEC + "z25_satisfies_abs_error",
    IMPL + "tCount_fullK25Ops",
    IMPL + "count_TOFF_k25DynCircuit",
    SPEC + "arcsinAncillas",
    SPEC + "arcsinProgram",
    SPEC + "arcsinK25ConstCost",
}


def inspect(repo, transcript):
    validate(repo)
    record = {"discoveries": PIN, "packages": {}, "axioms": {}}
    packages = json.loads((repo / "lake-manifest.json").read_text())["packages"]
    for pkg in packages:
        sub = repo / ".lake/packages" / pkg["name"]

        def git(*args):
            return subprocess.check_output(["git", *args], cwd=sub, text=True).strip()

        if git("rev-parse", "HEAD") != pkg["rev"] or git(
            "status", "--porcelain", "--untracked-files=no"
        ):
            raise ValueError("dependency drift: " + pkg["name"])
        record["packages"][pkg["name"]] = pkg["rev"]
    record["axioms"] = reports(transcript)
    return record


def reports(transcript):
    found = {}
    for name, allowed in re.findall(
        r"'([\w.]+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
        transcript,
    ):
        if name not in NAMES or name in found:
            raise ValueError("unexpected or duplicate axiom report: " + name)
        ax = sorted(x.strip() for x in allowed.split(",") if x.strip())
        if set(ax) - {"propext", "Classical.choice", "Quot.sound"}:
            raise ValueError("forbidden dependency: " + name + " " + str(ax))
        found[name] = ax
    if set(found) != NAMES:
        raise ValueError("missing or unexpected axiom reports: " + str(set(found) ^ NAMES))
    return found


if __name__ == "__main__":
    print(json.dumps(inspect(Path(sys.argv[1]), Path(sys.argv[2]).read_text()), indent=2))
