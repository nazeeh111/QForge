#!/usr/bin/env bash
# Run on Linux with Lean 4.35 and bubblewrap, in a clean directory.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
repo=$(cd "$1" && pwd)
mkdir -p "$2"
out=$(cd "$2" && pwd)
export PYTHONPATH="$root${PYTHONPATH:+:$PYTHONPATH}"
cd "$repo"
python3 -m qforge.k25.read_table "$repo" "$out"
lean --version | tee "$out/version.txt" | grep -F '4.35.0'
echo "::notice::Fetching pinned dependencies"
lake exe cache get
echo "::notice::Building released arcsine"
/usr/bin/time -v -o "$out/build.time" lake build QuantumComputationDiscoveries.Primitives.Arcsin
# No challenge module is imported into the solution or its axiom check.
echo "::notice::Rechecking named statements and axiom dependencies"
lake env lean "$root/reference/Audit.lean" | tee "$out/axioms.txt"
python3 "$root/reference/audit.py" "$repo" "$out/axioms.txt" | tee "$out/dependencies.json"
echo "::notice::Exporting fullK25Ops from the built solution"
python3 -m qforge.k25.extract "$repo" "$out"
cmp "$out/full.jsonl" "$out/parsed.jsonl"
echo "::notice::Full export equals the source parser, SHA256 $(sha256sum "$out/full.jsonl" | cut -d' ' -f1)"
echo "::notice::Reading the actual dynamic circuit and both values of each measurement guard"
if ! lake env lean -s 131072 --run "$root/reference/Dynamic.lean" > "$out/dynamic.qasm"; then
    head -c 1600 "$out/dynamic.qasm"
    exit 1
fi
python3 -I -S "$root/scripts/check_dynamic.py" --upstream "$out/dynamic.qasm" > "$out/dynamic.json"
echo "::notice::Whole upstream primitive stream matches the expanded literal export"
config=QuantumComputationSpecs/ChallengeJsons/Primitives/ArcsinK25ConstCost.json
/usr/bin/time -v -o "$out/comparator.time" lake comparator --config "$config" 2>&1 | tee "$out/comparator.txt"
cat "$out/build.time" "$out/comparator.time"
