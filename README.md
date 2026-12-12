# QForge

Compile a signed fixed-point function to a reversible quantum add-oracle and check the
emitted OpenQASM 3, resource counts and error certificate offline. This research compiler
targets small grids of 3–10 bits. A separate reproduction checks the 25-bit arcsine
construction released by Shirobokov and coauthors.

## Try arctangent

Use Python 3.10 or later. The installed compiler and the independent checker have no
third-party runtime dependencies. Choose a fresh output directory.

```sh
python3 -m pip install .
qforge compile examples/atan.json -o build/atan
qforge-check examples/atan.json build/atan
python3 -I qforge/check.py examples/atan.json build/atan --error-only
```

The example has 33 valid signed inputs and 4,096 input–accumulator pairs. The checker
uses the original specification, verifies the table with rational enclosures and
checks every basis column, including workspace and relative signs. It compares
the actual gate blocks using exact arithmetic. The numerical error bound applies
to the decoded increment before accumulation. Modular wrap is intentional.

The search varies the approximation, residual precision, address grouping,
lookup functions, ancilla reuse and adder. Trial scores use logical gates, including
conditional corrections on the worst branch. A search failure proves no lower bound.

## Reproduce the published case

The [paper](https://arxiv.org/abs/2611.09822v3) uses Q2.23 data and tolerance
1/8,000,000. Fetch the [pinned discoveries source](https://github.com/google-deepmind/formal-quantum-computation/tree/a88de8ff65d78af564b2373088ca369dc95f6547)
separately. Its code has its own license. The numerical replay needs Python and a
C++17 compiler with 128-bit integers. The full check also needs Linux, Lean
4.35.0, Git, bubblewrap, GNU time, the Mathlib cache and substantial disk space.

```sh
git init work/fqc
git -C work/fqc fetch --depth=1 https://github.com/google-deepmind/formal-quantum-computation.git a88de8ff65d78af564b2373088ca369dc95f6547
git -C work/fqc checkout --detach FETCH_HEAD
python3 reference/read_table.py work/fqc work/evidence
python3 reference/grid.py work/fqc work/evidence
python3 reference/replay.py work/evidence/parsed.jsonl work/evidence
bash reference/prove.sh work/fqc work/evidence
```

The grid test checks an independent evaluation and one varying accumulator per input.
Only a successful protected Lean check supports the universal released theorem.
The generated small circuits use a separate verifier. See the [manual reproduction
job](.github/workflows/reproduction.yml) for pinned inputs.

Original code is MIT licensed. No physical hardware performance is implied.
