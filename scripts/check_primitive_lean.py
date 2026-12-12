"""Compare the physical program evaluated by Lean with the executable OpenQASM.

This checker needs only Python and the pinned Lean project. It does not call
a QForge serializer or parser. The digest of the entire assembly (comments
included) is frozen independently of the executable stream.
"""

import argparse
import json
import subprocess
from hashlib import sha256
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ASSEMBLY = ROOT / "certificates/atan25/circuit.qasm"
# Instruction labels, primitive count, declarations, then the hashes of the
# complete file and of the executable lines including declarations.
PROGRAMS = {
    "atan25": (
        59600,
        109162,
        4,
        "cecfb257cb411b9fde1a3d7aa7a66062176dc7daaa29e30afd868ee5f83a4f08",
        "c7a9a9e7fdcaa834b008df310b5b9ffcdebf26c36b50b3b01cb66b04c3b4b0e1",
    ),
    "asin": (
        237,
        847,
        4,
        "9f46a2cad83986c0fbc5fd629e810334a13439c4ef98ddf8efcb80b788ed1ffb",
        "af4afe741fbfdb755b8de1971e7d4dcfbbebf037ba7f5c4edb4b638f4c6b27a9",
    ),
    "atan": (
        137,
        687,
        3,
        "3c8cad2b541870b39c17e86ad5afc7a525f2d973239cb0e2ac4a44b3ba94e020",
        "e7ab76a413521f71e5006a8ca6b15bc359e119858b9b9296e1031fb777a7d803",
    ),
}


def executable(raw, name="atan25"):
    groups, gates, header, _, _ = PROGRAMS[name]
    if not raw.endswith(b"\n") or not all(c == 10 or 32 <= c < 127 for c in raw):
        raise ValueError("OpenQASM encoding")
    lines = []
    block = 0
    for line in raw.splitlines(keepends=True):
        if line.startswith(b"//"):
            if line != f"// {block}\n".encode("ascii"):
                raise ValueError("different instruction label")
            block += 1
        else:
            lines.append(line)
    if block != groups or len(lines) != header + gates:
        raise ValueError("different physical program size")
    return b"".join(lines)


def binding(stream, raw, name="atan25"):
    _, gates, _, file_hash, stream_hash = PROGRAMS[name]
    body = executable(raw, name)
    if stream != body:
        raise ValueError("Lean physical program differs from executable OpenQASM")
    digest = sha256(raw).hexdigest()
    if digest != file_hash or sha256(stream).hexdigest() != stream_hash:
        raise ValueError("unreviewed assembly")
    return dict(primitives=gates, executable_sha256=stream_hash, qasm_sha256=digest)


def all_bindings(stream, wide=ASSEMBLY):
    header = b"OPENQASM 3.0;\n"
    prelude, *parts = stream.split(header)
    if prelude or len(parts) != len(PROGRAMS):
        raise ValueError("missing or additional Lean export")
    reports = {}
    for name, part in zip(PROGRAMS, parts, strict=True):
        path = wide if name == "atan25" else ROOT / "certificates" / name / "circuit.qasm"
        reports[name] = binding(header + part, path.read_bytes(), name)
    return reports


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--assembly", type=Path, default=ASSEMBLY, help="recompiled atan25 assembly")
    p.add_argument("--stream", type=Path, help="use the output of ExportPrimitives.lean")
    args = p.parse_args()
    if args.stream is None:
        stream = subprocess.check_output(
            ["lake", "env", "lean", "-s", "65536", "--run", "ExportPrimitives.lean"],
            cwd=ROOT / "proof-real",
        )
    else:
        stream = args.stream.read_bytes()
    result = all_bindings(stream, args.assembly)
    print("LEAN_PRIMITIVES", json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
