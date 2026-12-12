"""Validate the locked Lean dependencies and the transitive axiom reports."""

import json
import re
import subprocess
import sys
from pathlib import Path

from extract import PIN, validate

NAMES = {
    "arcsin_correctness",
    "arcsin_k25_const_cost",
    "exec_fullK25Ops",
    "z25_satisfies_abs_error",
    "tCount_fullK25Ops",
    "count_TOFF_k25DynCircuit",
    "arcsinAncillas",
    "arcsinProgram",
    "arcsinK25ConstCost",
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
    for name, allowed in re.findall(
        r"'([\w.]+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
        transcript,
    ):
        short = name.split(".")[-1]
        ax = sorted(x.strip() for x in allowed.split(",") if x.strip())
        if set(ax) - {"propext", "Classical.choice", "Quot.sound"}:
            raise ValueError("forbidden dependency: " + name + " " + str(ax))
        record["axioms"][short] = ax
    if set(record["axioms"]) != NAMES:
        raise ValueError(
            "missing or unexpected axiom reports: " + str(set(record["axioms"]) ^ NAMES)
        )
    return record


if __name__ == "__main__":
    print(json.dumps(inspect(Path(sys.argv[1]), Path(sys.argv[2]).read_text()), indent=2))
