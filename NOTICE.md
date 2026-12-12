# Sources and licensing

Original QForge code is available under the [MIT license](LICENSE).
The released arithmetic construction and its Lean data are by Google LLC,
copyright 2026, under [Apache 2.0](licenses/Apache-2.0.txt).
The exact upstream version is [a88de8f on discoveries](https://github.com/google-deepmind/formal-quantum-computation/tree/a88de8ff65d78af564b2373088ca369dc95f6547).

The Python translation of the fallback construction in `benchmarks/baselines.py`
and the corresponding gate identities, data extraction and integer arithmetic
in `qforge/k25/` adapt those definitions to an independent execution and
verification interface. Retain the Apache terms for that material. The [generated arcsine bundle](certificates/asin25/NOTICE.md)
includes the translated instructions and coefficients, with attribution.
No upstream checkout, Lean build products or external package cache is distributed here.
If you redistribute a generated translation of the upstream circuit, carry its
provenance and license with it.

[Qualtran](https://github.com/quantumlib/Qualtran) and
[QLOOM](https://github.com/nazeeh111/QLOOM) are optional runtime comparisons.
The [X Factor](https://github.com/nazeeh111/X-Factor) research workflow informed
the evidence checks and paper packaging. Each project keeps its own license.
