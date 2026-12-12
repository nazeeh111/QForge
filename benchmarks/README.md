# Reproduction

Use the [protocol](PROTOCOL.md) for interpretation. The standard library is
enough for compiler-only examples. The full benchmark also uses Python 3.12
and these upstream sources. From the QForge root run

```sh
python3.12 -m venv .venv
. .venv/bin/activate
python -m pip install -r benchmarks/requirements.txt
git init work/qualtran
git -C work/qualtran fetch --depth 1 https://github.com/quantumlib/Qualtran.git f559b12af459e7e97e6c6c382434431c03b903c9
git -C work/qualtran checkout --detach FETCH_HEAD
export PYTHONPATH="$PWD/work/qualtran:$PWD"
python -m benchmarks.run --development --out work/dev
python -m benchmarks.run --out work/holdout --compare results/heldout.json
```

A missing optional graph drawing package in Qualtran does not affect the
gate decompositions. `--case atan-7-unitary` restricts the run to one row
of specifications. Omit `--compare` to collect a new report. The output
directory is exclusive and contains the actual certificate bundles, search
traces, an append-only progress file, and the completed report. Times can
vary with host load. The comparison checks every other per-method field.

For a second implementation of the gate simulation, get QLOOM separately
and run the optional operator checks. Use Python 3.12 and the same environment.

```sh
git init work/qloom
git -C work/qloom fetch --depth 1 https://github.com/nazeeh111/QLOOM.git 26eab391c26f19b9855353087f237f325215e9d3
git -C work/qloom checkout --detach FETCH_HEAD
PYTHONPATH="$PWD/work/qloom/src:$PYTHONPATH" python -m benchmarks.crosscheck
```
