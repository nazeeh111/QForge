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
