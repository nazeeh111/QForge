# Compiler interface

An input is a JSON object. Each run requires a fresh output directory.
The checker takes the original specification separately and compares the
canonical JSON. Keep that external copy independent of the compiler output.

```json
{
  "function": "atan",
  "domain": ["-1", "1"],
  "bits": 25,
  "tolerance": "1/8000000",
  "workspace": 50,
  "model": "adaptive",
  "objective": "t",
  "budget": 48
}
```

| Field | Meaning |
|---|---|
| `function` | `asin`, `atan`, `sin`, `cos`, `sqrt` or `poly`. Angles are in radians. |
| `domain` | Closed rational interval within [−1, 1]. Square root requires nonnegative inputs. At least one grid point must be present. |
| `bits` | Total width of each two's-complement word. The scale is 2 raised to `bits − 2`. |
| `tolerance` | Absolute error of the decoded increment, at most 2. It excludes the intentional wrap of the accumulator. |
| `workspace` | Maximum clean quantum wires beyond the two data words, from 0 to 128. |
| `model` | `unitary` disallows measurement. `adaptive` permits a reused classical bit and correction gates. |
| `objective` | `t`, `gates` or `space`. The first counts T and T† equally. |
| `budget` | Maximum configuration proposals from 1 through 4,096. Screened and rejected proposals count. |
| `coefficients` | For `poly` only. One to seventeen rational values in ascending order from the constant term. |

Supply rationals as quoted fractions or decimal strings, or use JSON integers.
A raw JSON decimal, duplicate key, unknown field or Boolean in an integer
field is rejected. For example, `["0","1","-1/2"]` specifies x − x²/2.
The [polynomial example](../examples/polynomial.json) compiles
x − x³/6 + x⁵/120 on a narrower domain. Its certificate bounds the
specified polynomial itself. The [43-wire request](../examples/atan25-compact.json)
reproduces the smaller split arctangent layout in the workspace sweep.

## Check the signed grid

Run `qforge resolution SPEC` before a small-grid search or after it
exhausts its budget. The command emits a single JSON report on stdout.
The `spec_sha256` field identifies the canonical request. It writes no
files and uses no circuit proposal budget.

| Status | Exit | How to proceed |
|---|---:|---|
| `fits` | 0 | The independent numerical checker accepted a scalar table at the requested tolerance. Run `compile` and check the emitted circuit. |
| `blocked` | 2 | Every possible table violates the tolerance at the reported input. Reconsider width or tolerance in a separate specification. |
| `unresolved` | 3 | The enclosure or a direct scalar proof was inconclusive. Keep the original request for full verification. |
| Invalid request | 1 | Read stderr. This diagnostic covers 3–10 bits. Wider bundles have their own `--error-only` check. |

The `compile` command keeps its original exit codes. Exit 2 there means
the search exhausted its budget. For instance, the [five-bit arctangent
stress case](../results/heldout.json) fits the grid. The joint search
succeeded with one clean wire even though three other methods failed.
The grid check alone makes no claim about available workspace, phases,
gate counts or the existence of a circuit.

### Read the witness

For width *k*, the scale is *S* = 2^(k−2). Consider the smallest worst-case
error over tables whose values are signed integers from −2S through 2S−1,
divided by S. The report's `lower` and `upper` enclose that number as
rational strings. They can be null if a function enclosure fails.

1. At each valid input, the [independent scalar checker](../qforge/check.py)
   verifies that the true target lies within `radius` of `center`.
   Polynomial proposals keep the exact [rational coefficient values](https://docs.python.org/3/library/fractions.html).
   For other functions the host proposes a center. The checker uses rational
   inequalities, [trigonometric series](https://dlmf.nist.gov/4.19) and
   the [principal branches](https://dlmf.nist.gov/4.23). A failed enclosure
   cannot establish an obstruction.
2. Round S times the center to the nearest signed word and clamp to the
   signed range. Let *d* be the distance from its decoded increment to the
   center. The triangle inequality places the distance from the true target
   to the closest allowed increment between max(0, d − radius) and d + radius.
3. Take the maximum of each bound over the input grid. The witness gives
   an input attaining the lower bound. A direct scalar check can tighten
   the upper bound. Only a **strict** excess over the requested tolerance
   proves a grid obstruction.

For the [published arcsine stress request](../examples/asin-grid-limit.json)
the resulting bracket lies between 0.05956418 and 0.05956419 radians.
The witness at −7/8 complements the independent
[Lean endpoint theorem at +1](../proof-real/Resolution.lean). This diagnostic
is a rational computation, with no new Lean theorem. The separate
`checked_tolerance` of `7445523/125000000` is an outward-rounded value
that passed scalar verification on all 17 inputs. When present, that
field always identifies a directly checked tolerance. It does not grant
permission to loosen the original request or predict circuit resources.

## Supported compilation routes

* **3–10 bits.** All six functions. The default joint search varies a signed
  linear term, interpolation, coefficient and address precision, polarity,
  rounding, prefix sharing and accumulation. Use `--family template` to keep
  the linear term zero or `--family minterm` for direct products. Candidates
  are scored after primitive expansion. A bad candidate cannot authorize a
  circuit, and a failed proof can fall through to a more expensive plan.
* **11–25 bits.** Arctangent on the full interval with a positive tolerance.
  This route supports equal-sized dyadic bins and at most 14 address bits.
  It screens a bounded set of internal precisions and layouts, ranks a
  heuristic cost estimate, and verifies the emitted program. A feasible
  specification can exhaust this search. Only the supplied 25-bit layout
  has the dedicated wide Lean certificate.
* **25-bit arcsine.** Adaptive execution on the full interval, tolerance at
  least 1/8,000,000 and at least 50 clean wires. Pass `--discoveries PATH`
  pointing to the pinned checkout. A budget of one emits the literal
  translation. A larger budget permits a verified rewrite. The full grid
  check requires a C++17 compiler with 128-bit integer support.

The search is finite and incomplete. No best-known or globally optimal cost
is implied. Reducing the width changes the representable grid. Smaller grids
can make a tight tolerance unachievable, independent of gate count.

## Use the emitted operation

In all files wire 0 is the low accumulator bit. Wires k through 2k−1
hold x, least significant first. Initialize every higher wire to zero.
For arbitrary accumulator b, the increment is added modulo 2^k. The input
and clean workspace return exactly. The numerical promise applies only to
the requested input domain. Outside it the compiler may choose a completion.

The QASM file declares registers to make a standalone program. An invocation
with quantum data uses its body on the supplied registers, with the same
wire order and scratch conditions. Keep its classical bit private. Running
the complete file from the all-zero state is only one input. No initial
state preparation, measurement of the answer or device routing is included.

| Artifact | Checked content |
|---|---|
| `spec.json` | Canonical copy of the separately supplied input |
| `certificate.json` | Table or coefficient witness, bound, digests, resource record |
| `circuit.json` | Reversible instructions and optional stage boundaries |
| `circuit.qasm` | Expanded gates with checked instruction boundaries |
| `search.json` | Diagnostic candidate history, separate from the proof |

Released arcsine uses `ops.jsonl` in place of `circuit.json`, plus
`baseline.qasm` and `grid.txt`. Its checker verifies both exports. A
published search report additionally binds the trial log when replayed
with [the archive verifier](../scripts/verify_runs.py).

The compiler returns a nonzero exit code for invalid inputs and failed
verification. An existing output directory is never overwritten. A directory
left after a failed check is not evidence of a successful compilation.
