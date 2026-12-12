"""Reproduce an earlier routing variant that violates the T-depth goal."""

import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from qforge.k25 import export
from qforge.k25.replay import read_ops
from qforge.k25.verify_export import verify

ROOT = Path(__file__).resolve().parents[1]


def run():
    folder = ROOT / "certificates/asin25"
    ops = read_ops(folder / "ops.jsonl")
    parts = []
    literal_first = []
    for i, block in export.blocks(ops):
        g = block[0]
        if g[0] == "hg":
            gates = export.hg(g, export.route(export.visits(g)))
            earlier = min([export.hg(g), gates], key=len)
        else:
            gates = export.lower(block, True)
            earlier = gates
        parts.append((i, block, gates))
        literal_first.append((i, block, earlier))
    with TemporaryDirectory(prefix="qforge-route-", ignore_cleanup_errors=True) as tmp:
        path = Path(tmp) / "unconstrained.qasm"
        export.write_blocks(parts, path)
        alternate = verify(ops, path)
        export.write_blocks(literal_first, path)
        costs = verify(ops, path)
    baseline = verify(ops, folder / "baseline.qasm")
    if min(costs["t_depth"], alternate["t_depth"]) <= baseline["t_depth"]:
        raise ValueError("negative result changed")
    return dict(
        reason="T-depth regression",
        baseline_t_depth=baseline["t_depth"],
        preserve_literal_on_ties=costs,
        reroute_on_ties=alternate,
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--compare", type=Path)
    args = p.parse_args()
    r = run()
    if args.compare and r != json.loads(args.compare.read_bytes()):
        raise ValueError("unconstrained trial changed")
    print(json.dumps(r, indent=2))
