# Contributing to QForge

A new optimization needs a reproducible specification, the measured tradeoff
and a checker that rejects an incorrect version. Keep the checker independent
of the candidate generator. Every accepted operation must preserve the phase
contract and the state of all borrowed and clean wires.

Run the standard-library tests from the repository root.

```sh
python3 -m unittest discover -s tests -v
python3 scripts/verify_proofs.py
python3 scripts/registers.py --check
python3 scripts/viewer.py --check
python3 scripts/paper_data.py --check
```

For changes to arithmetic, test endpoints, signed wrap, a nonzero accumulator,
unused input codes and deliberate phase or reset mutations. Rehash the
mutated files when testing a semantic check. A hash mismatch by itself
says little about the checker behind it.

## Evidence and claims

* Protect the original request and the meaning of theorem statements. Changing
  a source pin needs a separate review of the new statement and dependencies.
* Keep candidate traces, failures and costs. Recheck the selected file bytes.
  Search estimates alone cannot support a reported improvement.
* Preserve the [original protocol](benchmarks/PROTOCOL.md) and results. A new
  search variant should use a separate development set and a new frozen split.
  Identify secondary analyses performed after seeing the held-out data.
* Include a counterexample, regression test or before-and-after certificate
  when reporting a verification gap. For upstream adaptations preserve the
  applicable license notices.

The [verification guide](docs/verification.md) explains the formal toolchains.
The [benchmark guide](benchmarks/README.md) covers optional comparison
dependencies. No hardware account or API key is needed.
