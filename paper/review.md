# Manuscript review and changes

A fresh-context Codex reviewer examined a frozen draft of *Checked quantum
add-oracles for fixed-point arcsine and arctangent* and its supporting
artifacts. The author and reviewer used the same model family. This is an
independent machine review. Human peer review and an arXiv submission have
not taken place.

The first review used packet
`ec96c615bbdfc291427fef6a4855ad404b28030ca26c815dfaf96adf2fc606b2`.
The reviewer judged the results technically supportable after targeted
revisions. Separate [implementation reviews](../docs/review.md) examined
the circuits and proof checks.

## What the reviewer tested

The reviewer regenerated the 1,025 coefficient rows and checked their
integer enclosure and layout inequalities. The reviewer also tested
32,768 forward and inverse multiplier pairs across all offsets, including
changes to both the low borrowed bit and the upper padding. The reviewer
checked the held-out tolerance draws, all 60 primary winners, 30 matched
control results, the resource histograms and numerical tables. They
compared the upstream counts and caveats against
[Appendix F](https://arxiv.org/pdf/2611.09822v3#page=31) and inspected all
eleven draft pages.

This reviewer did not rerun Lean, the full grid sweeps or all searches.
The separate clean-run evidence below covers those jobs. The initial review
predates the proofs about numbered wires and complex measurement records.
Separate [gate and channel reviews](../docs/review.md) cover those additions.

## Findings and resolutions

1. **The timing record predated the word-level theorem.** The old 9.72 s
   measurement omitted the signed arithmetic theorem. The
   [later replay](../results/replay.json) names that theorem. A
   [new clean run](../results/kernel.json) includes the complex column
   and resolution theorems as well. The [full replay](../results/channel.json)
   includes the gate, resource and channel statements. Times are attached
   to specific revisions and tasks.
2. **The headline changed the increment and measurement count.** On the
   negative grid, 2,463 split and folded increments differ by one code
   unit. The principal comparison is now 28,312 versus 16,472 T gates at
   identical folded coefficients and the same 2,132 measurements and
   4,264 dependent gates. The comparison with 42,528 T is retained with
   the actual control counts and rounding difference.
3. **SelectSwap has constant T count across feasible proposals at a given
   width and gate model.** The two-bank adaptation reconstructs all
   2ᵏ entries and uses a full-width adder. Section 7 gives its count and
   identifies which costs still respond to tuning.
4. **A T tie conceals a template win.** At seven-bit adaptive arcsine
   the template uses 69 fewer operations. Under the frozen score joint
   search wins eight and loses four. Combining the six unitary cases
   with post-hoc fixed controls yields six wins per method. Seven-bit
   arctangent accounts for 384 of 479 aggregate T gates saved.
5. **The upstream sources must be fetched.** The paper identifies the
   pinned discoveries revision and the separate checkout. It distinguishes
   four oracle bundles from five assembly programs including one baseline.
6. **Provenance and negative results needed clarification.** The paper
   credits the earlier sign and identity reductions, cites parity-network
   synthesis and counts both BDD terminals. The five-bit endpoint is now
   [proved impossible](../proof-real/Resolution.lean). The workspace
   stress cases remain bounded-search failures.

The [claim checker](../scripts/verify_claims.py) recomputes the signed
rounding differences, ties, matched score and the 440 parameter groups
among 1,064 arcsine proof leaves. The two [discarded routes](../results/unconstrained.json)
raise T-depth to 3,057 and 3,058. A [fresh benchmark run](https://github.com/nazeeh111/QForge/actions/runs/48947443722)
reproduced the stable fields and both negative routing results.

## Second reading

A fresh-context machine reviewer assessed all twelve pages of the revised
manuscript in packet
`a019201d72ff27fc1265663ea0c12acf5abb67d7e0697571f2aa7960abd69736`.
They found no substantive issue with the reported numerical, coherent or
resource claims. They recomputed the lookup count, all eight arcsine
translations, the logical and weighted depths, 60 primary and 30 matched
winner scores and all 352 eligible lowering costs. The reviewer compared
the 39-module receipt and both axiom reports to the protected sources.
They relied on the completed CI, search and grid records for the full
runs.

The abstract now names parity routing, which accounts for 3,944 of the
8,538 operations saved. Table 3 now states that 168 proposals were used
per workspace limit, giving 840 across five limits. The text identifies
the same-family machine reviewer who checked the 100,320-column sample.
The reviewer's observation that every selected joint slope was +1
motivated an additional post-hoc sensitivity experiment.

The [additional experiment](../benchmarks/UNIT_SLOPE.md) preserves the
original plans and budgets. A separate script validated the
[18 refitted selections](../results/unit_slope_scores.json). The abstract
and Section 9 report the resulting T-count ties. The paper now links to
the version containing this experiment. The independent review above
covered the earlier manuscript and prompted this follow-up.

## Review of the additional comparison

A third fresh-context reviewer from the same model family checked the
revised passages and experiment using packet
`2e471d47058edc9dbe5415b3df250f2c76f549d63287b9d00e904845637ab423`.
They rebuilt eligible direct, unit-slope and joint proposals with the
pinned synthesis routines and checked the selections. A separate count
from the 54 saved OpenQASM programs reproduced all 18 T-count ties,
16 identical pairs and both depth differences. The two exceptions
come from the order of lookup controls. This review covered the new
comparison. It relied on the existing Lean runs for the earlier claims.

The reviewer found two overstatements in the benchmark guide. We retried
all 48 settings in each case and certified the winner. Offline replay
checks ranks against recorded depths. Rebuilding the proposals checks
the depths of the unselected plans as well. The [corrected guide](../benchmarks/README.md)
distinguishes these steps. The [clean Linux rerun](https://github.com/nazeeh111/QForge/actions/runs/48957012059)
regenerated the reports and replayed the selected programs.
