"""Construction adapters. All methods end in the same verified add-oracle IR.

Small-grid adaptation of the equal-table-add structure at
google-deepmind/formal-quantum-computation, a88de8f, EqualTableAdd.lean.
Qualtran is invoked at run time. No gate counts are substituted for circuits.
"""

import random
from functools import lru_cache

from qforge import check
from qforge.circuit import inverse
from qforge.compiler import fit


def base_table(s, targets):
    """Nearest integer on the full signed domain, zero on invalid words."""
    k = s["bits"]
    return [round(targets.get(check.signed(i, k), 0)) % (1 << k) for i in range(1 << k)]


def released(s, table, split=0):
    """Clean SelectSwap with low-address split s. s=0 is the released fallback.

    The unary selection visits the least significant of the remaining input
    bits first. A single clean carry bank doubles as selection scratch.
    """
    k = s["bits"]
    if not 0 <= split <= k:
        raise ValueError("bad split")
    w = k * (1 << split)
    if w + k > s["workspace"]:
        raise ValueError("workspace")
    data = list(range(2 * k, 2 * k + w))
    bank = list(range(2 * k + w, 3 * k + w))
    make, erase = ("and", "unand") if s["model"] == "adaptive" else ("r0", "r1")

    def load(j, addr, c):
        if j == k - split:
            bits = sum(table[(addr << split) + i] << (k * i) for i in range(1 << split))
            return [
                ("cx", c, t) if c is not None else ("x", t)
                for i, t in enumerate(data)
                if bits >> i & 1
            ]
        q = k + split + j
        t = bank[j]
        first = ("cx", q, t) if c is None else (make, c, q, t)
        middle = ("x", t) if c is None else ("cx", c, t)
        last = ("cx", q, t) if c is None else (erase, c, q, t)
        return (
            [("x", q), first, ("x", q)]
            + load(j + 1, addr, t)
            + [middle]
            + load(j + 1, addr + (1 << j), t)
            + [last]
        )

    def ripple(j):
        a, b, c = data[j], j, bank[j]
        if j == k - 1:
            return [("cx", a, b), ("cx", c, b)]
        t = bank[j + 1]
        return (
            [("cx", c, a), ("cx", c, b), (make, a, b, t), ("cx", c, t)]
            + ripple(j + 1)
            + [("cx", c, t), (erase, a, b, t), ("cx", c, a), ("cx", a, b)]
        )

    swap = []
    for j in reversed(range(split)):
        u = k + j
        for i in range(k * (1 << j)):
            a, b, t = data[i], data[i + k * (1 << j)], bank[0]
            swap.extend(
                [("cx", b, a), (make, u, a, t), ("cx", t, b), (erase, u, a, t), ("cx", b, a)]
            )
    lookup = load(0, 0, None)
    seq = lookup + swap + ripple(0) + inverse(swap) + lookup
    return dict(qubits=3 * k + w, ops=list(map(list, seq))), table


@lru_cache(maxsize=1024)
def qualtran_block(name, width, data, model):
    """Lower Qualtran's actual Cirq decomposition down to its arithmetic leaves.

    The adapter uses a shared gate dictionary for the AND pair. Unitary mode
    replaces each guarded measurement inverse with the corresponding exact
    action on a computed product. No conclusions about native hardware follow.
    """
    import cirq
    import numpy as np
    from qualtran import QUInt
    from qualtran.bloqs.arithmetic.addition import Add
    from qualtran.bloqs.arithmetic.bitwise import XorK
    from qualtran.bloqs.basic_gates import CNOT, XGate
    from qualtran.bloqs.data_loading.qrom import QROM
    from qualtran.bloqs.mcmt.and_bloq import And

    if name == "qrom":
        size = len(data).bit_length() - 1
        gate = QROM.build_from_data(np.array(data, dtype=np.int64), target_bitsizes=(width,))
        for i, v in enumerate(data):
            if int(gate.call_classically(selection=i, target0_=0)[-1]) != v:
                raise RuntimeError("Qualtran QROM data mismatch")
    else:
        size = width
        gate = Add(QUInt(width))
    # Qualtran registers are big endian. Within each register the common IR
    # numbers the least significant qubit first.
    q = list(cirq.LineQubit.range(size + width))
    op = gate.on(*(q[:size][::-1] + q[size:][::-1]))
    context = cirq.DecompositionContext(cirq.GreedyQubitManager("tmp", maximize_reuse=True))
    ops = cirq.decompose_once(op, context=context)
    wire_ids = {wire: i for i, wire in enumerate(q)}
    result = []
    for inst in ops:
        w = [wire_ids.setdefault(wire, len(wire_ids)) for wire in inst.qubits]
        g = inst.gate
        bloq = getattr(g, "bloq", None)
        if isinstance(g, And):
            controls = [("x", i) for i, v in zip(w, [g.cv1, g.cv2]) if v == 0]
            kind = ("and", "unand") if model == "adaptive" else ("r0", "r1")
            result.extend(controls + [(kind[int(g.uncompute)], *w)] + controls[::-1])
        elif isinstance(bloq, XGate) or g == cirq.X:
            result.append(("x", *w))
        elif isinstance(bloq, CNOT) or g == cirq.CNOT:
            result.append(("cx", *w))
        elif isinstance(g, cirq.ControlledGate) and isinstance(
            getattr(g.sub_gate, "bloq", None), XorK
        ):
            if g.num_controls() != 1 or list(g.control_values.expand()) != [(1,)]:
                raise RuntimeError("unsupported XorK controls")
            v = int(g.sub_gate.bloq.k)
            result.extend(("cx", w[0], t) for i, t in enumerate(reversed(w[1:])) if (v >> i) & 1)
        elif isinstance(bloq, XorK):
            result.extend(("x", t) for i, t in enumerate(reversed(w)) if int(bloq.k) >> i & 1)
        else:
            raise RuntimeError(f"unsupported Qualtran operation {inst!r}")
    return tuple(result), len(wire_ids) - size - width


def remap(ops, mapping):
    return [(g, *(mapping[i] for i in w)) for g, *w in ops]


def qualtran(s, targets, config):
    k = s["bits"]
    p, drop, pol, order, bias = config
    width = k - p
    addresses = fit(s, targets, p, drop, 0, bias)
    table = [addresses.get(x >> drop, 0) << p for x in range(1 << k)]
    data = [0] * (1 << (k - drop))
    for i in range(len(data)):
        j = sum((((i ^ pol) >> old) & 1) << new for new, old in enumerate(order))
        data[j] = addresses.get(i, 0)
    if width + max(width - 1, k - drop - 1) > s["workspace"]:
        raise ValueError("workspace")
    loader, load_tmp = qualtran_block("qrom", width, tuple(data), s["model"])
    adder, add_tmp = qualtran_block("add", width, (), s["model"])
    temp = max(load_tmp, add_tmp)
    if width + temp > s["workspace"]:
        raise ValueError("workspace")
    scratch = list(range(2 * k, 2 * k + width))
    work = list(range(2 * k + width, 2 * k + width + temp))
    switches = [("x", k + drop + i) for i in range(k - drop) if pol >> i & 1]
    qrom = remap(loader, [k + drop + i for i in order] + scratch + work)
    add = remap(adder, scratch + list(range(p, k)) + work)
    circuit = switches + qrom + add + qrom + switches
    return dict(qubits=2 * k + width + temp, ops=list(map(list, circuit))), table


def lookup_plans(s):
    """Tuned approximation, address order and polarity, same proposal cap."""
    k = s["bits"]
    rng = random.Random(0xD1A6 + k)
    seen = set()
    i = 0
    while len(seen) < s["budget"] and i < 100 * s["budget"] + 100:
        if i < 12:
            p, d = [(0, 0), (1, 0), (0, 1), (1, 1), (2, 1), (0, 2)][i // 2]
            pol = 0
            order = list(range(k - d))
            bias = "nearest" if i % 2 == 0 else "sparse"
        else:
            p = rng.choice([0, 0, 1, 2])
            d = rng.choice([0, 0, 1, 1, 2])
            pol = rng.randrange(1 << (k - d))
            order = list(range(k - d))
            rng.shuffle(order)
            bias = rng.choice(["nearest", "sparse"])
        i += 1
        config = (p, d, pol, tuple(order), bias)
        if config not in seen:
            yield config
            seen.add(config)
