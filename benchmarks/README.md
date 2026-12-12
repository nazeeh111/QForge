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

## Check the saved runs offline

Each zip is an inventory of certificate bundles and trial logs. No third-party
package or network connection is needed. The large replay can take several
minutes. Start from the repository root.

```sh
python3 -I -S scripts/verify_runs.py heldout
python3 -I -S scripts/verify_runs.py matched
python3 -I -S scripts/verify_runs.py segmented
python3 -m benchmarks.latency --compare results/latency.json
python3 scripts/viewer.py --check
python3 scripts/paper_data.py --check
```

The archive checker reconstructs the external specifications, checks file
inventories, digests, selected candidates, the arithmetic, all gates and the
reported costs. A rejection log proves that the bounded procedure reported
failure. To check the unsuccessful proposals themselves, reproduce the search.

## Match measurement and feedforward counts

The original adaptive comparison permits the same primitives but uses different
numbers of measurements. A separate, post-hoc sensitivity analysis requires
exactly `bits` measurements and `2 * bits` dependent primitives. Run after
the held-out search, in the same environment.

```sh
python -m benchmarks.matched work/holdout --out work/control --compare results/matched.json
```

The trace digest must agree with the frozen study. Rebuild eligible proposals
and check their original costs. Keep the first k measured erases and use the
four-T relative-phase adjoint for each additional erase. On a known product
the adjoint has sign exponent ab(1 − ab) = 0. A proposal with fewer than k
erasable products is ineligible. Rank again and check each accepted circuit
including all signs. This spends no additional search slots. It does spend
additional compilation and verification time. These six cases reuse the same
inputs and should never be counted as new held-out cases.

## Reproduce the arctangent layouts

```sh
python3 -m benchmarks.wide --out work/layouts --compare results/segmented.json
```

Five fixed ablations hold coefficient precision and the 50-wire budget
constant. The default and unitary searches each allow 48 proposals. A
separate five-point workspace sweep allows 168 proposals at every point.
The selected widths in the trace are allocated wires. These are development
experiments. The sweep's two narrowest designs use smaller approximation
intervals, so compare at the shared requested tolerance.

For the latency calculation, the primitive DAG is rebuilt from OpenQASM and
compared with the certificate. Measurements take ten ticks plus two for the
decision, a gate takes one, and the empty factory releases its first magic
state after one period. A tick of one microsecond is illustrative. The larger
of the dependency length and the state supply requirement is a model lower
bound. No routing, code distance, distillation failure rate, storage overhead
or device calibration is included.

## Audit comparisons and negative results

```sh
python3 -I -S scripts/verify_claims.py --compare results/comparisons.json
python3 -m benchmarks.unconstrained --compare results/unconstrained.json
```

The first command derives paired scores, recalculates the SelectSwap
T counts, enumerates the signed rounding changes between the folded and
unfolded approximations, and groups the released 1,064 verification
records into 440 contiguous coefficient runs. The second command rebuilds
the unconstrained parity tours with both choices of tie order and checks
each export. Those tours save operations and regress on T-depth. The
selected circuit enforces a T-depth limit.

This two-bank SelectSwap adaptation always expands the table and adder to
full width. In adaptive mode its T count at width k is
`4 * (2**k + 3*k - 5)` for every feasible proposal. Unitary mode doubles that
count. Tuning can change Clifford costs and depth, but cannot improve this
T expression. This is a limitation of the implemented comparator.

The stronger arctangent ablation compares the folded residual before
and after recoding. Its coefficients, control counts, allowed domain,
tolerance and workspace agree. The split comparison only holds the request
fixed. Its negative-grid rounding differs on 2,463 codes.

## Arcsine with identical controls

```sh
python3 -m benchmarks.asin_ablation --compare results/asin_ablation.json --out work/ablation
```

This reassembles all eight combinations of affine, parity and conditional
correction rewrites from the frozen pair of exports. It first checks their
digests and macro boundaries. Each reconstructed program must pass the
independent expansion checker. The comparison also hashes the ordered
subsequence of every measurement and conditional primitive with its
operands. The baseline and `affine+parity` use the exact same sequence.
The latter reduces the total from 58,122 to 52,841 operations, depth from
45,247 to 39,015 and T-depth from 3,042 to 3,036. All eight programs have
100 logical qubits, 3,698 T gates and 834 measurements. The fully rewritten
version further lowers the conditional count from 15,617 to 12,360.

## Is a slope search necessary here?

After observing that every selected joint plan used slope +1, we reran
the [direct template with that one change](UNIT_SLOPE.md). We retried
all 48 settings per case and certified the selected program. This is a
post-hoc control on the original data.

Of 576 primary proposals, 370 failed accuracy screening, 194 retained
estimates and 12 were certified. The fixed-control pass reused 288
adaptive slots. There were 185 accuracy failures, six plans with too few
erasures, 91 estimates and six certified winners.

Refitting also made 52 formerly screened settings eligible. Four became
winners for five- and seven-bit arctangent across both models. Reusing
only the configurations that passed the original screen would miss them.

| Joint versus fixed +1 | Cases | T wins / ties / losses | Full-score wins / ties / losses | Identical circuits |
|---|---:|---:|---:|---:|
| Original gate permissions | 12 | 0 / 12 / 0 | 1 / 11 / 0 | 11 |
| Exact adaptive controls | 6 | 0 / 6 / 0 | 1 / 5 / 0 | 5 |
| Unitary and exact controls | 12 | 0 / 12 / 0 | 1 / 11 / 0 | 11 |

The final row reuses the first two groups. Only five-bit adaptive
arctangent differed. Joint search reduced depth from 208 to 206 under
adaptive permission and from 238 to 234 with fixed controls. The winning
lookup orders differ, `[1,2,0]` for joint search and `[2,1,0]` for the
fixed slope. This exchanges the order of two controls in four instructions
without changing the primitive counts. All 18 T counts matched.

The results support subtracting the identity on these two functions.
They provide no T-count evidence for searching multiple slopes over
a tuned unit-slope template.

The [trial record](../results/unit_slope.json) includes CPU time, elapsed
time, accuracy screens, insufficient erasures and rechecked circuit costs.
See the [paired scores](../results/unit_slope_scores.json) and
[winning programs](../results/unit_slope.zip). Both the generator and
replay use only the standard library.

```sh
python3 -S -m benchmarks.unit_slope --out work/slope --compare results/unit_slope.json
python3 -I -S scripts/verify_unit_slope.py --compare results/unit_slope_scores.json
```

To package the rerun in a fresh file, add `--pack work/slope --archive
work/slope.zip` to the second command. The verifier compares each proposed
configuration with its frozen template parent. It checks the lowering
formulas for T gates, operations, width and control counts, verifies ranks
from the recorded costs, and replays all 18 selected programs. Regenerate
the proposals to recompute nonwinner depths. Proposal hashes exclude timings.
