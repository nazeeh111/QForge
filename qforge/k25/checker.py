"""Independent checks of the pinned arcsine data and both QASM translations.

No Lean evaluator is invoked here. The mapping of the protected upstream
theorem to the pinned stream is separately reproduced by reference/prove.sh.
"""

import time
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

from qforge import check as v

from .extract import PIN
from .grid import check_grid
from .replay import EXPECTED, grid_replay, read_ops
from .verify_export import verify

# Frozen unoptimized translation. Rehashed identity padding must never
# enlarge the denominator of a benchmark improvement.
BASELINE = "e285f0589ae41759c554205049a33ce729e2e27bdea5b8e5bceceb0f490a06f5"
GRID = "6e9c2e8557b4f4a0b1f82bd9b616964bb548929402a2bb3513ea64cf83a85ed3"
VALUES = "0d552324169ba88a6337ccbddf0ae20dd7ef56854c4cdccadaa2f9c6d2880436"
ERROR = "1/8000000"
FORMAT = "qforge/asin-release/1"


def specification(s):
    v.need(
        type(s) is dict
        and set(s)
        == {"bits", "function", "domain", "model", "workspace", "budget", "tolerance", "objective"},
        "released specification fields",
    )
    v.need(s["function"] == "asin" and s["model"] == "adaptive", "expected adaptive asin")
    v.need(type(s["bits"]) is int and s["bits"] == 25, "released width must be 25")
    v.need(type(s["workspace"]) is int and 50 <= s["workspace"] <= 128, "requires 50 clean qubits")
    v.need(type(s["budget"]) is int and 1 <= s["budget"] <= 4096, "budget")
    v.need(s["domain"] == ["-1", "1"], "released domain must be [-1,1]")
    v.need(s["objective"] in ("t", "gates", "space"), "objective")
    v.need(Fraction(ERROR) <= v.frac(s["tolerance"]) <= 2, "released tolerance")


def manifest(s):
    return dict(
        format=FORMAT,
        spec_sha256=v.digest(s),
        pin=PIN,
        ops_sha256=EXPECTED,
        grid_sha256=GRID,
        positive_le32_sha256=VALUES,
        error_bound=ERROR,
        synthesis_error=0,
    )


def check(folder, expected, *, error_only=False):
    start = time.perf_counter()
    folder = Path(folder)
    specification(expected)
    cert = v.load(folder / "certificate.json")
    binding = manifest(expected)
    v.need(v.canonical(v.load(folder / "spec.json")) == v.canonical(expected), "different spec")
    v.need(
        type(cert) is dict and set(cert) == set(binding) | {"baseline", "resources"},
        "released certificate schema",
    )
    v.need(
        v.canonical({k: cert[k] for k in binding}) == v.canonical(binding), "released data binding"
    )
    data = (folder / "grid.txt").read_bytes()
    v.need(sha256(data).hexdigest() == GRID, "different approximation coefficients")
    result = dict(error_bound=ERROR, valid_inputs=16777217)
    if not error_only:
        ops = read_ops(folder / "ops.jsonl")
        v.need(
            sha256((folder / "baseline.qasm").read_bytes()).hexdigest() == BASELINE,
            "literal baseline changed",
        )
        primary = verify(ops, folder / "circuit.qasm")
        baseline = verify(ops, folder / "baseline.qasm")
        v.need(v.canonical(primary) == v.canonical(cert["resources"]), "cost or assembly mismatch")
        v.need(
            baseline["qasm_sha256"] == BASELINE
            and v.canonical(baseline) == v.canonical(cert["baseline"]),
            "different baseline",
        )
        v.need(expected["budget"] > 1 or primary == baseline, "one candidate budget")
        result.update(resources=primary, baseline=baseline, synthesis_error=0)
    # Compile only the verifier's own source. Run on a private copy of pinned data.
    with TemporaryDirectory(prefix="qforge-grid-", ignore_cleanup_errors=True) as tmp:
        root = Path(tmp)
        tables = root / "grid.txt"
        tables.write_bytes(data)
        numerical = check_grid(tables, root)
        v.need(
            numerical["positive_le32_sha256"] == VALUES
            and numerical["signed_by_oddness"] == 16777217,
            "numeric replay mismatch",
        )
        result["grid"] = numerical
        if not error_only:
            t = time.perf_counter()
            grid_replay(ops, (root / "values.bin").read_bytes())
            result.update(replay_seconds=time.perf_counter() - t, accumulators_per_input=1)
    result["seconds"] = time.perf_counter() - start
    return result
