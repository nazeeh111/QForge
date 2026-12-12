"""Compile the released construction using a local checkout of discoveries."""

from qforge.check import canonical

from . import checker, export, grid, read_table
from .extract import validate
from .replay import read_ops
from .verify_export import verify


def compile_release(s, out, repo):
    checker.specification(s)
    if out.exists():
        raise ValueError(f"output already exists: {out}")
    source = validate(repo)
    stream = read_table.serialized(read_table.stream(source))
    out.mkdir(parents=True)
    (out / "spec.json").write_bytes(canonical(s))
    (out / "ops.jsonl").write_bytes(stream)
    ops = read_ops(out / "ops.jsonl")
    grid.extract(source, out)
    baseline = out / "baseline.qasm"
    circuit = out / "circuit.qasm"
    export.write(ops, baseline, False)
    initial = verify(ops, baseline)
    selected = initial
    trials = [dict(method="literal", status="checked", cost=initial)]
    if s["budget"] > 1:
        export.write(ops, circuit, True)
        lowered = verify(ops, circuit)
        trials.append(dict(method="phase-and-affine", status="checked", cost=lowered))
        if lowered["gates"] < initial["gates"] and all(
            lowered[k] <= initial[k]
            for k in ("logical_qubits", "t", "measurements", "feedforward", "depth", "t_depth")
        ):
            selected = lowered
    if selected == initial:
        circuit.write_bytes(baseline.read_bytes())
    trace = dict(family="discoveries", selected=int(selected != initial), trials=trials)
    (out / "search.json").write_bytes(canonical(trace))
    cert = dict(**checker.manifest(s), baseline=initial, resources=selected)
    (out / "certificate.json").write_bytes(canonical(cert))
    return checker.check(out, s)
