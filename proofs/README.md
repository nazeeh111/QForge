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
The normalized branch rule, wire convention, source-to-IR bridge, bit ordering,
QASM parsing and cost schedule are parts of the translation trust boundary.
No theorem asserts that a hardware backend executes the QASM.

To emit another closed instance, first compile a bundle, then run
`python3 -m qforge.lean SPEC BUNDLE FILE.lean` in the repository root.
Append `--check` to require an exact byte match. Run
`lake env lean /absolute/path/to/FILE.lean` in this directory. Kernel evaluation
is exponential in the precision and can require substantially more resources
than the Python verifier. An emitted file is a proof candidate until checked.
