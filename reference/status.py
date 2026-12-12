"""Expose selected reproducibility diagnostics through GitHub check annotations."""

import re
import sys
from pathlib import Path


def annotate(title, message, level="notice"):
    s = re.sub(r"https?://\S+", "[remote]", message)
    s = re.sub(r"/home/runner/work/[^ /]+/[^ /]+/", "", s)
    s = s.replace("%", "%25").replace("\r", "%0D").replace("\n", "%0A")
    print(f"::{level} title={title}::{s[:3600]}")


if __name__ == "__main__":
    out = Path(sys.argv[1])
    for f in (
        "version.txt",
        "dependencies.json",
        "comparator.txt",
        "build.time",
        "comparator.time",
        "grid.json",
        "replay.json",
        "cost.json",
        "dynamic.json",
    ):
        path = out / f
        if path.exists():
            content = path.read_text(errors="replace")
            if f.endswith(".time"):
                content = "\n".join(
                    line
                    for line in content.splitlines()
                    if any(
                        key in line
                        for key in ("Elapsed", "Maximum resident", "User time", "Exit status")
                    )
                )
            annotate(f, content[-3400:])
    if sys.argv[2] != "0":
        log = (out / "lean.log").read_text(errors="replace").splitlines()
        selected = [
            line
            for line in log
            if re.search(
                "error|failed|killed|exception|permission|bwrap|memory|invalid|rejected", line, re.I
            )
        ]
        annotate("Lean diagnostics", "\n".join((selected[-12:] + log[-7:]))[-2500:], "error")
