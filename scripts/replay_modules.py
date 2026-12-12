"""Replay every pinned numerical or circuit proof with the 4.33.1 kernel."""

import argparse
import os
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify_proofs import PINNED, ROOT, pinned_sources


def modules():
    pinned_sources(ROOT)
    reviewed = {Path(p).stem for p in PINNED if p.startswith("proof-real/") and p.endswith(".lean")}
    sources = {p.stem for p in (ROOT / "proof-real").glob("*.lean")}
    if reviewed != sources:
        raise ValueError(f"real-library source set changed: {sorted(reviewed ^ sources)}")
    # Run the text emitters separately. None supplies a proof.
    for serializer in ("ExportAtan", "ExportPrimitives", "ExportRewrites", "ExportNormalize"):
        reviewed.remove(serializer)
    shared = ["QForge.Semantics", "QForge.Asin", "QForge.Atan"]
    for name in shared:
        key = "proofs/" + name.replace(".", "/") + ".lean"
        if key not in PINNED:
            raise ValueError("shared library root missing: " + name)
    return shared + sorted(reviewed)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--list", action="store_true", help="only print the checked module set")
    args = parser.parse_args()
    names = modules()
    if args.list:
        print("\n".join(names))
        return
    os.chdir(ROOT / "proof-real")
    os.environ["LEAN_NUM_THREADS"] = "1"
    os.execvp("lake", ["lake", "env", "leanchecker", "-v", *names])


if __name__ == "__main__":
    main()
