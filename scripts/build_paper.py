"""Build the unbranded paper exclusively from a deterministic source archive."""

import argparse
import hashlib
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parents[1]
PAPER = ROOT / "paper"
SOURCES = ("main.tex", "tables.tex")
NONPORTABLE = re.compile(
    rb"/(?:Users|home|private|Volumes|mnt)/|(?<![A-Za-z])[A-Za-z]:[\\/]|\\write18|\\input\s*\|"
)
PROBLEMS = re.compile(
    r"undefined (?:references|citations)|(?:Citation|Reference) [^\n]+ undefined|"
    r"multiply.defined labels|Label\(s\) may have changed|Overfull \\[hv]box|Missing character:",
    re.IGNORECASE,
)


def archive(out):
    with ZipFile(out, "x") as z:
        for name in SOURCES:
            item = ZipInfo(name)
            item.external_attr = 0o100644 << 16
            data = (PAPER / name).read_bytes()
            if NONPORTABLE.search(data):
                raise ValueError("nonportable source")
            z.writestr(item, data, compress_type=ZIP_DEFLATED)


def build(src, target):
    target.mkdir()
    with ZipFile(src) as z:
        if tuple(z.namelist()) != SOURCES:
            raise ValueError("unexpected manuscript input")
        for name in SOURCES:
            data = z.read(name)
            if data != (PAPER / name).read_bytes():
                raise ValueError("source archive drift")
            (target / name).write_bytes(data)
    env = {
        k: v
        for k, v in os.environ.items()
        if k not in ("TEXINPUTS", "BIBINPUTS", "BSTINPUTS", "TEXMFOUTPUT", "LUAINPUTS")
    }
    env.update(
        SOURCE_DATE_EPOCH="946684800",
        openin_any="p",
        openout_any="p",
        TEXMFHOME=str(target / ".empty"),
        TEXMFLOCAL=str(target / ".empty"),
    )
    for _ in range(3):
        process = subprocess.run(
            [
                "pdflatex",
                "-no-shell-escape",
                "-halt-on-error",
                "-interaction=nonstopmode",
                "-recorder",
                "main.tex",
            ],
            cwd=target,
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
        )
        if process.returncode:
            raise ValueError(process.stdout[-1500:].decode(errors="replace"))
        log = (target / "main.log").read_text(errors="replace")
        if _ >= 1 and not PROBLEMS.search(log):
            break
    if PROBLEMS.search(log):
        raise ValueError("typesetting failed: " + PROBLEMS.search(log).group())
    pdf = (target / "main.pdf").read_bytes()
    if not pdf.startswith(b"%PDF-"):
        raise ValueError("PDF missing")
    return pdf


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument(
        "--check", action="store_true", help="compile the checked-in archive and leave it untouched"
    )
    p.add_argument(
        "--bitwise", action="store_true", help="also compare PDF bytes with this TeX installation"
    )
    args = p.parse_args()
    subprocess.run([sys.executable, ROOT / "scripts/paper_data.py", "--check"], check=True)
    out = PAPER / "source.zip"
    final = PAPER / "paper.pdf"
    with tempfile.TemporaryDirectory(prefix="qforge-paper-", ignore_cleanup_errors=True) as scratch:
        tmp = Path(scratch)
        src = out if args.check or args.bitwise else tmp / "source.zip"
        if src != out:
            archive(src)
        pdf = build(src, tmp / "build")
        if args.bitwise and final.read_bytes() != pdf:
            raise ValueError("PDF bytes differ, check the TeX distribution and fonts")
        if src != out:
            out.write_bytes(src.read_bytes())
            final.write_bytes(pdf)
        print("source", hashlib.sha256(src.read_bytes()).hexdigest())
        print("rebuilt PDF", hashlib.sha256(pdf).hexdigest())


if __name__ == "__main__":
    main()
