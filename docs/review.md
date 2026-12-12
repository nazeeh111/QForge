# Independent technical review

The reviews used fresh-context Codex reviewers from the same model family.
Reviewers received a bounded question, a frozen file inventory and local
evidence. They could write isolated probes. The author of the changes
adjudicated findings and ran the repairs. This process provides a separate
machine review. It has no external human peer-review decision.

The short identifiers below are prefixes of SHA-256 review-packet digests.
They identify the inputs seen by a reviewer. The public reproduction
commands and regression fixtures can be used independently of those private
review packets.

## Six-bit coherent arithmetic · faa1f1de20d4

The reviewer evaluated the OpenQASM gate bodies on all 4,096 columns of each
six-bit circuit. Both measurement outcomes agreed at erasure. The observed
complex residuals were below 6 × 10⁻¹⁵. The reviewer recounted gates and
depth, and checked all 33 valid decoded inputs for each function.

| Finding | Resolution |
|---|---|
| A coordinated change to both generated Lean statements and their generator could weaken the claimed theorem without changing the allowed axioms. | Pin independently reviewed bytes for the statements, semantics, manifests, build roots and input specifications. Rehash the build before querying dependencies. |
| An equivalent gate expansion padded by T and T† passed the matrix checker at 202 T, but the original macro list still summed to 200. The emitted theorem would fail. | Require primitive and macro T and measurement counts to agree before emitting a Lean resource theorem. The alternate circuit remains valid at its actual cost. |

The original examples retained their proof bytes. [Regression tests](../tests/test_protection.py)
exercise both mutations. The released checker, source locks and toolchains
must themselves come from a trusted revision.

## Released arcsine · b84cf9e1141b

The reviewer re-extracted all 19,705 instructions and the coefficient data.
A separate simulation of both exported programs covered 4,515 valid inputs,
four accumulators each and three measurement schedules. The reviewer confirmed
the 3,698 macro sum, both primitive histograms and the distinction between
that equality and the upstream bound. A rational check of the reported
worst input confirmed a margin above 8.97 × 10⁻¹² radians.

A padded baseline could previously inflate the count by 2,000 operations
while preserving its action. The release checker now pins the literal
translation's hash. The original padded fixture fails. Another probe
showed that the dependency audit could accept unrelated declarations
sharing a short name. It now requires all nine fully qualified names exactly
once. [Negative tests](../tests/test_reference.py) reject renamed, duplicate,
missing and disallowed reports. The [new protected replay](https://github.com/nazeeh111/QForge/actions/runs/48941992387)
passed both source identity and comparator checks.

## Segmented arctangent · 13dda923dda8 and f30e6d30e926

An initial review tested the full, split and signed residual layouts,
including both gate models at 11 bits. An independent sweep of the
25-bit scalar grid agreed with the compressed representation. Thirteen
tampered bundles were rejected. The documentation now distinguishes a
wholly unused bin from the partially valid bin starting at +1. Unused
offsets in that bin can retain the endpoint correction.

A fresh review covered the folded, recoded circuit. The reviewer compared
all 1,025 reachable coefficient rows to Lean, checked the residual range
and replayed 73,730 columns across 8,193 signed inputs. Tests included
bin boundaries and accumulator wraps. Eighteen targeted faults, including
phase-only, correction and borrowed-word mutations, were rejected. The
independent count reproduced 16,472 T gates, 109,162 operations and 2,132
measurements.

A scalar-only certificate remained useful with a missing circuit, even
when unrelated digest fields had been altered. The explicit `--error-only`
mode still has exactly this limited scope. The [combined proof audit](../scripts/verify_proofs.py)
now requires the pinned arctangent certificate, a full on-disk circuit check
and a byte comparison against the formal coefficient witness. Its regression
probe omits the circuit and then substitutes an invalid digest.

An earlier [Linux replay](https://github.com/nazeeh111/QForge/actions/runs/48945299063)
also verified all eight real-number and word-level modules against their
imports, including the later arithmetic theorem. The specialized Boolean
checker and QASM interpreter remain outside the Lean kernel.

## Numbered gate proof · 34d1457c0076

A new reviewer independently reconstructed the 59,600 arctangent
instructions using the Lean definitions and the coefficient rows. Every
wire index agreed with the evaluated export and the JSON. Exact path
sums for all six local block types in this circuit confirmed their
complex columns, the two measurement outcomes and reset. The reviewer
checked 100,320 input and accumulator pairs across 14,331 signed inputs,
covering all 1,025 reachable magnitude bins. Wire 24 changed during
accumulation in 28,884 cases. All guards, input bits, scratch bits,
output values and final phases passed.

The reviewer identified two errors that keep the classical truth table
intact. Omitting the conditional CZ at zero-based instruction 73 changes
the relative phase of inputs −8,388,608 and −8,388,607 for outcome one.
Replacing instruction 26,276 by its adjoint distinguishes −8,298,495
from −8,388,608. Both use accumulator zero. The
[regression test](../tests/test_phase_witness.py) checks these witnesses.
The reviewer found no correctness blocker for the stated coherent gate map.

The local replay command still named only ten modules. The [updated
guide](verification.md) and Linux workflow now use the same entry point
to derive the module set from the protected source inventory. The
[Linux replay at 6e646f7](https://github.com/nazeeh111/QForge/actions/runs/48952141457)
covered all 33 modules at that revision including the shared semantics and
the final statement. The [saved record](../results/wires.json) lists the
module names, qualified axiom dependencies and both stream hashes.

The review covered the per-destination amplitude equality and squared
factor. At that revision the inference to a normalized input and the
partial trace over records still relied on the mathematical argument in
the paper. The reviewer did not rerun the entire kernel replay or grid sweep.

## Resource and channel recheck · 14b1310da18c

The recheck reproduced both phase witnesses and passed all six protection
tests. The local and CI replay command now covers 39 modules. The
[full replay](https://github.com/nazeeh111/QForge/actions/runs/48954824701)
matches that list, includes all six added modules and matches the
[evaluated instruction and circuit hashes](../results/channel.json).
The guide now includes the negative tests. The earlier 33-module run
above applies to the earlier revision alone.

The second reviewer rederived every gate count and logical depth and checked
the partial trace equation. Normalization uses a finite sum over reference
components. Include each occupied component once when interpreting that sum
as the norm of a physical state. The revised paper and guide state this
condition.

## Verification attempts that did not finish

A direct kernel evaluation of a single recursive counter over all 59,600
instructions was stopped after an hour on a heavily loaded development
host. This is an interrupted experiment, with no inference about mathematical
difficulty or asymptotic performance. The accepted proof derives the lookup
cost by induction and counts arithmetic blocks separately. It also uses a
general projection lemma to avoid expanding the entire program when selecting
the two components of a certified pair. The initial projection reached the
elaborator's recursion limit. The final Linux replay checked both counts.

## Replication

A [separate clean run](https://github.com/nazeeh111/QForge/actions/runs/48945295455)
regenerated the primary, fixed-control and segmented experiments, compared
all stable fields, replayed 104 accepted circuits and checked eight failure
logs. It also exercised the offline viewer at seven viewport widths.
[Qiskit imported all five published files](https://github.com/nazeeh111/QForge/actions/runs/48942237042).
The [updated evidence run](https://github.com/nazeeh111/QForge/actions/runs/48952143595)
verified all eight arcsine combinations and the ordered measurement and
correction sequences. An earlier test had matched two controls at once.
The revised browser test targets the chart button and checks its displayed
digest against the saved results. These are replication tests. The gate
proofs establish the universal guarantee.

Two earlier upstream attempts stopped when the runner denied the comparator's
user namespace. The successful job uses a compatible runner and tests
bubblewrap before building. The first standalone Qiskit job failed during
the importer step. A compatible dependency resolution succeeded, and the
workflow now pins the exact versions from that run.

The [manuscript review](../paper/review.md) covers the experimental design,
interpretation of the results and the replication instructions.

## Tighter numerical bounds · 8e7ec33992c4

A fresh reviewer checked the [supplemental scalar bounds](verification.md#how-close-are-the-25-bit-errors-to-the-tolerance)
against the two frozen grid runs. They recovered the arcsine increment
4,092,728 from the leaf starting at input 3,932,192 and the arctangent
increment 3,102,562 from coefficient row 397. A positive binomial series
for arcsine and angle subtraction for arctangent provided independent
rational enclosures at the two witnesses.

Both increments exceed the true scaled values. With the smaller claimed
upper radii the integer residuals at the witnesses were 1,097 and 1,089.
At the proposed lower endpoints they were −940 and −1,384. The reviewer
also checked zero and both ends of each domain. The exact witness
inequalities establish the lower bounds. A failed interval test on its
own would be inconclusive.

This review used the saved sweeps for full coverage. The
[replay](../scripts/verify_margins.py) compares both grids, tested radii,
certificate hashes and witness increments with the [record](../results/margins.json).

## Direct primitive execution · 9e53b40740ed

A fresh reviewer compared the two-path interpreter with explicit complex
amplitudes on 696 four-wire programs. Both implementations accepted 192
and rejected 504 in that set. The reviewer independently decoded 700
columns from seven wide batches. The count of 33,554,434 paired columns
includes both signs of the endpoint. Those two endpoints coincide in
their low 24 bits and repeat two accumulator values.

The reviewer also found a separate valid program the interpreter
rejected. An X after the opening Hadamard exchanged the paths before
measurement. The interpreter previously assumed that the first path
always produced zero. The [fix](../scripts/primitive_paths.py) exchanges
both the wires and the phase on the affected columns before projecting.
The original comparison, the new example and a [regression with
input-dependent path order](../tests/test_primitive_paths.py) passed on
replay. The reviewer reported these findings before the session ended.
The corrected implementation was retested by the author.

The short replay and grid-coordinate checks are separate from the full
primitive sweep in the [certificate workflow](../.github/workflows/certificates.yml).
For the 25-bit cases the latter covers both coordinate ranges in pairs.
Universal quantification over the Cartesian product is a proof obligation.


## Physical execution and normalization

A fresh automated reader reviewed a fixed packet covering the new Lean
proofs, both render checks, test cases, and three assembly files. It checked
4,096 input and accumulator pairs for each six-bit function and 426 sampled
wide pairs. It reported no discrepancy in its phase, reset, arithmetic or
resource checks.

The reader found a real limitation in the earlier normalization statement.
A list of reference labels can omit or repeat a component. It also pointed
out that testing 100 positions differs from equality on total assignments.
The new [proof](../proof-real/PrimitiveNorm.lean) sums over all assignments
and the entire finite reference basis. Injectivity rules out collisions,
and all amplitudes outside the finite image vanish. The [small version](../proof-real/SmallNorm.lean)
uses the same argument. The reader also distinguished the full mathematical
branch history from the one-bit control register. We added a preparation
and readout harness for the external importer. The [build and replay](../results/physical.json)
checked the revised normalization statements and actual Lean output.
