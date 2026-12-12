#!/usr/bin/env bash
# Run on Linux with Lean 4.35 and bubblewrap, in a clean directory.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
repo=$(cd "$1" && pwd)
mkdir -p "$2"
out=$(cd "$2" && pwd)
cd "$repo"
python3 "$root/reference/read_table.py" "$repo" "$out"
lean --version | tee "$out/version.txt" | grep -F '4.35.0'
lake exe cache get
/usr/bin/time -v -o "$out/build.time" lake build QuantumComputationDiscoveries.Primitives.Arcsin
# No challenge module is imported into the solution or its axiom check.
lake env lean "$root/reference/Audit.lean" | tee "$out/axioms.txt"
python3 "$root/reference/audit.py" "$repo" "$out/axioms.txt" | tee "$out/dependencies.json"
python3 "$root/reference/extract.py" "$repo" "$out"
cmp "$out/full.jsonl" "$out/parsed.jsonl"
sha256sum "$out/full.jsonl"
config=QuantumComputationSpecs/ChallengeJsons/Primitives/ArcsinK25ConstCost.json
/usr/bin/time -v -o "$out/comparator.time" lake comparator --config "$config" 2>&1 | tee "$out/comparator.txt"
cat "$out/build.time" "$out/comparator.time"
