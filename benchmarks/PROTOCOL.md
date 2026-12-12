# Hold-out protocol

The experiment asks whether spending a fixed search budget on a linear term
and a smaller nonlinear residual helps, compared with spending it entirely on
a direct table. The primary score is the sum of T and T† counts, followed by
total operations, logical qubits and depth. Compare methods only within a row
of identical specifications. Report every row, including failures and ties.

## Split

Development uses four and six bits. After publishing this protocol and its
implementation, put that commit's full hexadecimal SHA in `seed.txt`. The
generator in [run.py](run.py) hashes the seed with function and width to
choose a tolerance of 5/8, 6/8, 7/8 or 9/8 of one last-place unit. Use both
asin and atan, all of [-1,1], widths 5, 7 and 8, and both unitary and adaptive
execution. Each pair gets the same tolerance. The workspace limit is 3k
clean wires in addition to 2k data wires. These are held-out specifications
within known functions. There is no claim about unseen function families.

Two separate five-bit stress tests exercise under-resolution and constrained
space. Exclude them from the primary summary. A failed bounded search is
not an impossibility result. Do not tune on the held-out outputs. Record any
post-freeze correction and repeat the affected rows.

## Candidates

* **Released** translates the generic fallback's `equalTableAddSteps k 0`,
  including its zero carry wire. Use nearest-grid data for signed asin and
  zero outside the domain. Atan is a table substitution in the same network.
  This fixed construction gets one proposal.
* **SelectSwap** implements a clean two-bank form of the blocking strategy of
  Low, Kliuchnikov and Schaeffer, using the released lookup/swap/ripple structure
  with split 1. Vary precision, address grouping, layout, polarity and rounding.
  This is a method adaptation and uses clean workspace.
* **Qualtran** calls QROM and Add on the real data and translates the resulting
  Cirq operations, including negative controls and variable spacing. It uses
  the same 48 proposal configurations as SelectSwap, in the same order.
  Qualtran's ancilla labels are reused between disjoint calls. The unitary
  variant implements the guarded inverse with a relative-phase gate.
* **Template** tunes direct positive and mixed-polarity Boolean interpolation,
  shared prefixes, rounding including coefficient-aware choice, precision, bin
  size, adder, don't-care completion and order. It keeps the linear term zero.
* **Joint** can also remove a signed linear term and search the residual.
  It must fit direct and residual candidates into the same total budget.

Each tunable method receives a ceiling of 48 distinct configuration proposals
per case. Infeasible precision choices, workspace violations and failed checks
consume slots. The seeded draws, tie order and duplicate elimination are in the
frozen code. This is an evaluation-count budget. Report actual counts and CPU
and wall time separately. There is no equal-time or global-optimality claim.
Every method builds the same modular-add contract and passes the same acceptance
checks. Estimated candidates are ranked by expanded primitive cost. Check in
order until the first success, recording failed proofs. Other estimates are
unverified. For each winner replay the saved bytes again with cold verification
caches. Timings are observations, excluded from exact replay comparisons.

## Cost and limitations

The primitive alphabet is X, H, Z, S, S†, T, T†, CX and CZ, with measurement
and a single reused classical bit in adaptive mode. Unitary rows forbid both
measurement and feedforward. Record counts on the branch that executes every
correction. A controlled correction costs one gate and one use of feedforward.
Measurement itself is one operation. The ASAP schedule respects every shared
qubit and serializes accesses to the classical bit. T-depth uses this same
dependency graph with only T and T† of weight one. Count all allocated clean
qubits, even idle wires within a network. Connectivity is unrestricted.
No routing, factory throughput, physical error rate or runtime speedup follows.

The separate released k=25 instance has a different input size and circuit
family. Compare its exports only against one another. The published piecewise
arcsine baseline in Table S2 of arXiv:2611.09822v3 has a looser accuracy and a
lower-bound accounting convention. Do not include its ratio in matched wins.
