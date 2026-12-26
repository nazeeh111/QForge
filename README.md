# <img src="viewer/mark.svg" width="32" height="32" alt=""> QForge

A compiler for signed, fixed-point quantum arithmetic. Give it a function,
domain, word width, error tolerance and clean-qubit limit. It emits a reversible
add-oracle, OpenQASM 3, a search trace and certificates you can check without
rerunning the optimizer.

[Check a small grid](#check-the-grid-before-search) · [Compiler interface](docs/specification.md) · [Proofs and trust boundary](docs/verification.md) · [Tradeoff viewer](viewer/index.html) · [Technical paper](paper/paper.pdf) · [LaTeX source](paper/source.zip)

Preprint DOI: [10.6084/m9.figshare.35411197](https://doi.org/10.6084/m9.figshare.35411197) (CC BY 4.0, Dec 18, 2026).

## Compile arctangent

Use Python 3.10 or newer. The compiler and the arctangent verifier have no
third-party Python dependencies. Choose a new directory for each build.

```sh
git clone https://github.com/nazeeh111/QForge.git
cd QForge
python3 -m venv .venv
. .venv/bin/activate
python -m pip install .
qforge compile examples/atan25.json -o build/atan25
qforge-check examples/atan25.json build/atan25
python -I -S qforge/check.py examples/atan25.json build/atan25 --error-only
```

The last command checks only the scalar error against the original request.
The full check also validates the circuit, workspace, phases, exported gates
and resource counts. Run `bash scripts/clean_check.sh` in a clone to build
a wheel from the current commit, regenerate three examples byte for byte
and run the independent C++17 arctangent grid and circuit replay.

The arithmetic contract is
**|b, x, 0⟩ → |b + z(x) mod 2ᵏ, x, 0⟩**.
The accumulator can be arbitrary. The error bound applies to the signed
increment before the modular addition. Wires 0 through k−1 hold b, the next
k hold x, and higher wires start and finish clean. The logical synthesis
error relative to the certified integer oracle is zero.

## Check the grid before search

For **3–10 bits**, `qforge resolution` checks the signed increments available
at every requested input. No gate search or output directory is needed.

```sh
qforge resolution examples/half-step.json
qforge compile examples/half-step.json -o build/half-step
qforge-check examples/half-step.json build/half-step
```

The [decimal example](examples/half-step.json) lies just above half a grid
step. The tolerance is exactly 1/16. Only the increment **+1/8** fits, even
though rounding the coefficient to a binary float would allow zero.
The complete check covers all **1,024 input–accumulator pairs**.

Try `qforge resolution examples/asin-grid-limit.json` to see a blocked
request. Exit 2 is expected. At input **−7/8**, every five-bit increment
misses the target by more than **0.05956418** radians. Increasing the
search budget cannot meet **0.001** on this grid. The report includes
a checked tolerance for a separate request. It never changes the input.
[Read the witness and distinguish search failure from impossibility](docs/specification.md#check-the-signed-grid).

## Two 25-bit results

Both examples cover every representable input in [−1, 1] at tolerance
1/8,000,000 radians, with 25 input, 25 output and 50 clean qubits.

| Adaptive circuit | T + T† | Operations | Depth | T-depth | Measurements | Conditional gates |
|---|---:|---:|---:|---:|---:|---:|
| [Arcsin · literal release](certificates/asin25/baseline.qasm) | 3,698 | 58,122 | 45,247 | 3,042 | 834 | 15,617 |
| [Arcsin · fixed controls](results/asin_ablation.json) | 3,698 | 52,841 | 39,015 | 3,036 | 834 | 15,617 |
| [Arcsin · rewritten](certificates/asin25/certificate.json) | 3,698 | 49,584 | 35,891 | 3,036 | 834 | 12,360 |
| [Arctan · split intercept](results/segmented.json) | 42,528 | 272,440 | 232,790 | 38,318 | 8,224 | 16,448 |
| [Arctan · folded residual](results/segmented.json) | 28,312 | 151,386 | 137,927 | 27,252 | 2,132 | 4,264 |
| [Arctan · recoded residual](certificates/atan25/certificate.json) | 16,472 | 109,162 | 98,389 | 15,404 | 2,132 | 4,264 |

**Arcsine.** The [published result](https://arxiv.org/abs/2611.09822v3)
was reproduced from the [pinned discoveries branch](https://github.com/google-deepmind/formal-quantum-computation/tree/a88de8ff65d78af564b2373088ca369dc95f6547).
The [protected Lean comparison](https://github.com/nazeeh111/QForge/actions/runs/48947451466)
passed. The export from the built solution matches our parser on all 19,705
instructions. The 1,064 proof records use 440 groups of approximation
parameters. Rewriting affine blocks and signed parity paths saves **5,281
operations** with the measurement and conditional instructions byte for
byte unchanged. Rewriting the corrections saves another 3,257, for a
**14.69%** total reduction. The T-qubit product stays at 369,800. The
historical estimate in Table S2 uses a looser accuracy target and omits
some costs, so we exclude it from matched comparisons.

**Arctangent.** Recoding the multiplier cuts **41.82% of T gates** from
the folded residual circuit. Both versions compute identical increments
and use the same workspace. The [control sequence test](tests/test_phase_witness.py)
compares all 2,132 measurements and 4,264 conditional gates in order,
including their operands. Against the split layout the reduction is 61.27%
at the same tolerance and width.
That comparison also changes the measurement count and the rounding of
[2,463 negative inputs](results/comparisons.json) by one grid unit.
The unitary version needs 25,000 T gates and no measurements. A [workspace sweep](results/segmented.json)
finds 22,384 T gates with 43 clean wires and 16,288 with 64.

![Number of wires each stage of the folded arctangent uses and its T cost](docs/registers.svg)

The product register doubles as temporary storage during lookup and
addition. The multiplier borrows the accumulator itself. Its inverse works
even after the accumulator changes. [Rebuild this diagram](scripts/registers.py)
directly from the checked instructions.

## What is proved

| Target | Lean checks | External checks |
|---|---|---|
| Released 25-bit arcsin | Protected clean coherent map and cost bound, with locked dependencies and allowed axioms | Two independent exports, signed grid, guards, phases, measurement corrections and primitive costs |
| Generated 25-bit arctan | [109,162 primitive instructions](proof-real/PrimitiveOracle.lean) for every accumulator, [normalized branches](proof-real/PrimitiveNorm.lean) and a real bound for 16,777,217 valid inputs | All lookup addresses, decision diagrams for 36 arithmetic and reflection stages, exact local gate matrices and an independent full-grid replay |
| Six-bit asin and atan | [Expanded programs](proof-real/SmallPhysical.lean), [normalization](proof-real/SmallNorm.lean), resource theorems and real tolerance | All 4,096 input–accumulator pairs per program and both measurement outcomes where applicable |

The [arctangent proof](proof-real/WireSpec.lean) constructs the circuit
from checked coefficients. Lean [expands the macros](proof-real/Expand.lean)
onto numbered wires and proves the complex amplitudes for every measurement
history. Each history has probability 2⁻²¹³² for any normalized input, even
when entangled with a finite reference. Discarding the record yields the
ideal channel. The [resource theorem](proof-real/PrimitiveSizes.lean) counts
the very same list, including the 4,264 conditional operations.

The [export checks](scripts/check_primitive_lean.py) compare every executable
line of the three generated programs with Lean's output. Qiskit imported
all five distributed programs. Translation still relies on the Lean evaluator,
rendering, the standard gate conventions and external schedule checks.

See the [verification guide](docs/verification.md), [clean kernel replay](results/physical.json),
[benchmark and parser records](results/kernel.json), [implementation review](docs/review.md)
and [manuscript review](paper/review.md).

## Explore the tradeoffs

Open [viewer/index.html](viewer/index.html) in a browser from the clone. The
data and font are embedded. Choose a function, precision and measurement
model, inspect a verified circuit's hashes and export the visible rows to CSV.

Across 12 held-out specifications, joint search used fewer T gates than the
tuned template **8 times**, tied once and lost 3 times. The template wins the tie
on total operations, so the full score gives 8 wins and 4 losses. The adaptive subset
had five wins and a tie. A separate analysis fixing actual measurement
and feedforward counts split those six comparisons **3–3**. Combined with
the six unitary cases, the matched score is **6–6**. Seven-bit arctangent
accounts for 384 of 479 T gates saved across those twelve cases.

**A simpler template matched every T count.** All selected joint plans
used slope +1. After seeing this, we [refit the same direct-template settings](benchmarks/UNIT_SLOPE.md)
with that slope. The [post-hoc check](results/unit_slope_scores.json)
matched 18 of 18 T counts and 16 of 18 circuit hashes. Joint search won
only on depth in two five-bit arctangent cases. The measurements support
using the residual on these inputs. They show no extra T savings from
searching multiple slopes.

Eight stress-test searches exhausted their budgets, including one rejected
certificate. [Lean proves](proof-real/Resolution.lean) that no five-bit
output meets the 1/1,000 arcsine tolerance at +1. The separate workspace
failures establish no impossibility result.

```sh
python -I -S scripts/verify_runs.py heldout
python -I -S scripts/verify_runs.py matched
python -I -S scripts/verify_runs.py segmented
python -I -S scripts/verify_unit_slope.py --compare results/unit_slope_scores.json
python -I -S scripts/verify_claims.py --compare results/comparisons.json
```

The [frozen protocol](benchmarks/PROTOCOL.md) uses 48 proposals per tunable
method and one for the fixed fallback. Its comparators include an adaptation
of the generic released fallback, clean SelectSwap, actual Qualtran QROM
and Add decompositions, and tuned template search. The [reproduction guide](benchmarks/README.md)
covers rebuilding the data, QLOOM cross-checks and the illustrative latency
model. The [clean Linux experiment run](https://github.com/nazeeh111/QForge/actions/runs/48957012059)
regenerated all non-timing results and exercised the viewer.

## Load a compiled circuit in Qiskit or PennyLane

Two standalone examples compile a circuit, load the OpenQASM 3 export, and check every basis state against its certificate.

- [`examples/qiskit_atan_asin_demo.py`](examples/qiskit_atan_asin_demo.py) covers the 6-bit unitary arctangent and the adaptive arcsine, then simulates all 64 inputs on Aer.
- [`examples/pennylane_atan_demo.py`](examples/pennylane_atan_demo.py) covers the 6-bit unitary arctangent and loads that export with PennyLane `from_qasm3`. PennyLane 0.45 imports unitary exports only.

QForge is not published on PyPI. From a clone, install this checkout:

```sh
python3 -m pip install .
python3 -m pip install qiskit==2.6.3 qiskit-aer==0.18.4 qiskit-qasm3-import==0.6.0
python3 examples/qiskit_atan_asin_demo.py
```

For PennyLane 0.45:

```sh
python3 -m pip install .
python3 -m pip install pennylane
python3 examples/pennylane_atan_demo.py
```

## Scope and reuse

The general backend covers 3–10 bits for asin, atan, sine, cosine, square root
and rational polynomials. Segmented arctan supports 11–25 bits. The 25-bit
arcsine route specializes the published construction. Rebuilding its exports
requires the [separate checkout](docs/verification.md#released-arcsine).
Its numerical replay and the independent arctangent sweep require C++17 with
128-bit integers. No global optimality is claimed.

[Contributing](CONTRIBUTING.md) · [MIT license](LICENSE) · [Upstream and font notices](NOTICE.md)
