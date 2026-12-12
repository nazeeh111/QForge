# What Lean proves

This project needs Lean 4.36.0 and its bundled standard library. In this directory
run `lake build`. Both concrete gate lists and their exact increment tables are
literal data. The evaluator is reduced by the kernel with `decide +kernel`.
On Linux use `lake check` for a clean export and kernel replay. It needs bubblewrap
and a runner supporting unprivileged user namespaces.

* [Semantics](QForge/Semantics.lean) defines the bit/sign action of each gate.
  A sticky guard records any attempt to compute into a dirty target or erase
  a wire that is not the claimed product. A row packs all accumulator values.
  `readRun` projects arbitrary bit planes to scalar executions. `sound` lifts a
  successful replay to all inputs, accumulator words and declared wires.
* `coherent` gives equality of amplitudes for every destination and finite
  superposition, with no unidentified global or input-dependent sign. The
  coefficient type can include a reference system. For each measured AND
  inverse the equal positive normalization factor is suppressed. The
  `erase_branch` theorem proves sign cancellation and reset for either outcome.
* [Asin](QForge/Asin.lean) and [Atan](QForge/Atan.lean) instantiate these results.
  The cost statements check T counts, measurements and workspace for their
  gate lists. Full primitive schedules are independently recomputed in Python.
* [Real bounds](../proof-real/Examples.lean) proves the 3/64 tolerance against
  Mathlib for the decoded values on every valid signed Q2.4 input. To replay in
  `proof-real/`, run `lake exe cache get` and `lake build` with its own toolchain.
  It has a separate dependency graph. Run `python3 scripts/real_cases.py --check`
  in the repository root to link those tables to the checked artifacts.

Outside Lean, the standalone verifier checks the IR and compares the actual
Clifford+T blocks on all allowed columns using integer cyclotomic arithmetic.
The source-to-IR bridge, bit ordering, evaluator, QASM parsing and cost
schedule are parts of the translation trust boundary.
No theorem asserts that a hardware backend executes the QASM.

To emit another closed instance, first compile a bundle, then run
`python3 -m qforge.lean SPEC BUNDLE FILE.lean` in the repository root.
Append `--check` to require an exact byte match. Run
`lake env lean /absolute/path/to/FILE.lean` in this directory. Kernel evaluation
is exponential in the precision and can require substantially more resources
than the Python verifier. An emitted file is a proof candidate until checked.

## Segmented arctangent

The 25-bit coefficient proof uses a separate real-number argument. It has
no dependency on the floating-point generator. In the repository root run
`python3 scripts/atan_proof.py --check`. This binds the 1,025 reachable rows
to [CheckedAtan](../proof-real/CheckedAtan.lean) and the externally supplied
specification. Run `python3 scripts/verify_proofs.py real` after fetching the
Mathlib cache in `proof-real` to rebuild and audit the named theorems.

* [AtanChord](../proof-real/AtanChord.lean) proves the short-step arctangent
  bounds, the angle addition identity on this partition, concavity and a
  one-sided chord bound by convexity of arctangent plus a quadratic.
* [AtanEndpoints](../proof-real/AtanEndpoints.lean) propagates integer
  enclosures in units of 2⁻⁴⁶. Each step adds at most two units of uncertainty.
* [AtanCertificate](../proof-real/AtanCertificate.lean) proves soundness
  including the singleton endpoint, negative inputs, flooring and signed
  interpretation. The closed kernel evaluation proves the requested
  1/8,000,000 bound. The independent checker reports a tighter rational bound.
* [Recoding](../proof-real/Recoding.lean) checks borrowed-word cancellation,
  sign extension and complementing the output to subtract a magnitude.
  The physical gate proof uses these identities. The decision diagram
  checker tests the actual submitted program independently.

[Local gate columns](../proof-real/LocalGates.lean) interprets the integer
coefficient evaluator in the complex numbers and proves the actual normalized
X, CX, Toffoli, relative-phase pair and clean AND columns. It also checks
the Hadamard measurement amplitude, conditional sign and reset. Run
`python3 -I -S scripts/check_gates.py` to match the frozen dictionary to the
published body bytes, including both arcsine AND expansions. The phase-path
and quadratic blocks of released arcsine still use the external verifier.
[Resolution](../proof-real/Resolution.lean) proves a genuine impossibility
result for the five-bit endpoint stress test, independent of the compiler.

The [protected release workflow](../reference/prove.sh) checks a separate
upstream library and its own official challenge, dependencies and toolchain.
No proof file imports the unsolved challenge as a premise.

[The folded arithmetic theorem](../proof-real/AtanArithmetic.lean)
checks every reachable row's signed range, proves the exact addition for
each valid input and arbitrary 25-bit accumulator, and shows that the
product register returns to its loaded value before the inverse lookup.
It models both halves of the borrowed word explicitly. The return pass
reads the changed accumulator. The release audit requires both the
pinned numerical file and a full replay of that same bundle. A scalar-only
check cannot replace this audit.

## The 25-bit circuit proof

Start at [the interface theorem](../proof-real/WireSpec.lean). It supplies
one signed integer increment per input, valid for every accumulator and
every outcome record. The [superposition theorem](../proof-real/WireCoherent.lean)
identifies the unnormalized amplitudes at every destination. It includes
an arbitrary reference system. The following parts can be inspected
separately.

* [The labelled wire rules](../proof-real/WireLogic.lean) describe partial
  gates, signed composition, a frame for untouched wires and inversion.
  [Soundness](../proof-real/WireSound.lean) connects each derivation to the
  same signed evaluator as the small-grid proofs.
* [The exact gate expansion](../proof-real/WireBranch.lean) uses complex
  columns or a projected Hadamard with feedforward. The amplitude for each
  record is a positive power of the inverse square root of two, independent
  of the data. Its squared norm is 2 raised to minus the measurement count.
* [The layout](../proof-real/WireLayout.lean) combines the actual lookup
  and arithmetic gate lists. The [lookup proof](../proof-real/WireLookup.lean)
  handles both directions and an inactive subtree with arbitrary target data.
  The [multiplier proof](../proof-real/WireMultiply.lean) includes all
  signed digits and three corrections. [The composition](../proof-real/WireProduct.lean)
  uses different borrowed words in the forward and inverse proofs.
* [The output theorem](../proof-real/WireCertified.lean) verifies the gate
  action and the signed range of the decoded result. [The binder](../scripts/check_wide_lean.py)
  compares all 59,600 instructions with the evaluated Lean definition. Run
  it after a successful build of the real library.

[The channel proof](../proof-real/WireChannel.lean) checks that the images
of two distinct allowed inputs and accumulators cannot collide. It derives
the probability of each record for a normalized vector on finite support
and the density matrix after summing over the classical record.

[The resource theorem](../proof-real/WireResources.lean) states the exact
16,472 T gates and 2,132 measurements for this same circuit. It combines
the kernel counts for the arithmetic blocks with a recurrence for the
lookup tree. Each non-root interior node contributes one clean AND and
one erase. The recurrence and the pruning test are checked against the
actual coefficient rows. The [expanded program theorem](../proof-real/PrimitiveSizes.lean)
also counts 109,162 operations and 4,264 feedforward instructions.
The schedule remains external.

## Numbered instructions and output files

[Physical execution](../proof-real/Primitive.lean) acts on complex functions
of complete wire assignments. It consumes each supplied outcome in order
and updates a single classical bit. The [lifting proof](../proof-real/Ports.lean)
retains every untouched wire while a local operation acts on the selected
ports. [Expansion](../proof-real/Expand.lean) and [linearity](../proof-real/PrimitiveLinear.lean)
give the [full arctangent statement](../proof-real/PrimitiveOracle.lean)
and [six-bit instances](../proof-real/SmallPhysical.lean) for the actual
ordered primitive lists. The [wide](../proof-real/PrimitiveNorm.lean)
and [general](../proof-real/SmallNorm.lean) squared norms sum over all
wire assignments and the entire finite reference basis.

The numerical library builds the same source for the core gate definitions
with its own pinned toolchain. The two builds exchange source. Run
`python3 -I -S scripts/check_primitive_lean.py` after the build to compare
the evaluated primitive lists with the executable lines. The actual wire
substitution is proved. The output rendering, evaluator, text comparison,
OpenQASM semantics and schedule are external.
