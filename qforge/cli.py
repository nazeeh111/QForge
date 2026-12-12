"""CLI for compile and replay."""

import argparse
import json
import subprocess
import sys
from collections import Counter
from pathlib import Path

from . import __version__, check
from .compiler import Exhausted, compile_to


def main(argv=None):
    p = argparse.ArgumentParser(prog="qforge")
    p.add_argument("--version", action="version", version=f"QForge {__version__}")
    commands = p.add_subparsers(dest="command", required=True)
    c = commands.add_parser("compile", help="synthesize and verify a new bundle")
    c.add_argument("spec", type=Path)
    c.add_argument("-o", "--out", type=Path, required=True, help="new output directory")
    c.add_argument("--family", choices=("joint", "template", "minterm"), default="joint")
    c.add_argument("--discoveries", type=Path, help="pinned source checkout for 25-bit asin")
    v = commands.add_parser("check", help="verify a bundle against an external specification")
    v.add_argument("spec", type=Path)
    v.add_argument("bundle", type=Path)
    v.add_argument("--error-only", action="store_true")
    a = p.parse_args(argv)
    if a.command == "check":
        return check.main([str(a.spec), str(a.bundle)] + (["--error-only"] if a.error_only else []))
    try:
        result = compile_to(check.load(a.spec), a.out, a.family, discoveries=a.discoveries)
    except Exhausted as e:
        print(e, dict(Counter(t["status"] for t in e.attempts)), file=sys.stderr)
        return 2
    except (
        OSError,
        subprocess.SubprocessError,
        ArithmeticError,
        ValueError,
        TypeError,
        RecursionError,
    ) as e:
        print(f"cannot compile: {e}", file=sys.stderr)
        return 1
    print(json.dumps(result, indent=2))
    return 0
