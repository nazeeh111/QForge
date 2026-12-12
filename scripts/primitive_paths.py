"""Exact path simulation for the primitive gate language used by QForge.

Each integer is a bit plane over a batch of basis inputs. One state consists
of all wire planes and three more planes for the exponent of exp(i*pi/4).
A Hadamard opens two equally weighted paths. A second Hadamard must collapse
them exactly, or measurement must project them to equal-probability records.
No instruction boundaries, intermediate representation or gate dictionary
are read. Circuits requiring more than two simultaneous paths are rejected.
"""

import re
from collections import Counter

PRIMITIVE = re.compile(
    r"(h|x|z|s|sdg|t|tdg|cx|cz|m\[0\] = measure) "
    r"q\[(0|[1-9][0-9]*)\](?:, q\[(0|[1-9][0-9]*)\])?;"
)


def require(condition, why):
    if not condition:
        raise ValueError(why)


def parse(raw):
    """Parse the executable lines of a restricted OpenQASM 3 file."""
    require(raw.endswith(b"\n") and all(c == 10 or 32 <= c < 127 for c in raw), "encoding")
    lines = [line for line in raw.decode("ascii").splitlines() if not line.startswith("//")]
    require(lines[:2] == ["OPENQASM 3.0;", 'include "stdgates.inc";'] and len(lines) >= 3, "header")
    decl = re.fullmatch(r"qubit\[([1-9][0-9]*)\] q;", lines[2])
    require(decl, "unknown qubit register")
    width = int(decl[1])
    adaptive = lines[3:4] == ["bit[1] m;"]
    ops = []
    for line in lines[3 + int(adaptive) :]:
        cond = re.fullmatch(r"if \(m == 1\) \{ (.+) \}", line)
        gate = PRIMITIVE.fullmatch(cond[1] if cond else line)
        require(gate, "unrecognized instruction")
        tag = gate[1].replace("m[0] = measure", "measure")
        ports = [int(i) for i in gate.groups()[1:] if i is not None]
        require(len(ports) == 1 + int(tag in {"cx", "cz"}), "wrong arity")
        require(len(set(ports)) == len(ports) and max(ports) < width, "invalid ports")
        require(not cond or (adaptive and tag in {"x", "z", "cx", "cz"}), "conditional")
        require(tag != "measure" or adaptive, "undeclared measurement register")
        ops.append((tag, ports[0], ports[-1], bool(cond)))
    return width, ops


def resources(n, ops):
    """Recompute both critical paths. All classical dependencies share one bit."""
    times, t_times = [0] * (n + 1), [0] * (n + 1)
    counts = Counter()
    for tag, a, b, cond in ops:
        controls = cond or tag == "measure"
        counts["if_" + tag if cond else tag] += 1
        for clock, weight in ((times, 1), (t_times, int(tag in ("t", "tdg")))):
            end = weight + max(clock[a], clock[b], clock[n] if controls else 0)
            clock[a] = clock[b] = end
            if controls:
                clock[n] = end
    return dict(
        logical_qubits=n,
        gates=len(ops),
        counts=dict(counts),
        depth=max(times),
        t_depth=max(t_times),
        t=counts["t"] + counts["tdg"],
        measurements=counts["measure"],
        feedforward=sum(v for k, v in counts.items() if k.startswith("if_")),
    )


def act(bits, phase, tag, a, b, full):
    """One permutation or diagonal gate. Add the phase exponent modulo eight."""
    if tag == "cx":
        bits[b] ^= bits[a]
    elif tag == "x":
        bits[b] ^= full
    elif tag == "cz":
        phase[2] ^= bits[a] & bits[b]
    elif tag == "z":
        phase[2] ^= bits[b]
    elif tag in ("s", "sdg"):
        phase[2] ^= bits[b] & (phase[1] if tag == "s" else ~phase[1])
        phase[1] ^= bits[b]
    elif tag in ("t", "tdg"):
        carry = bits[b] & (phase[0] if tag == "t" else ~phase[0])
        phase[2] ^= carry & (phase[1] if tag == "t" else ~phase[1])
        phase[1] ^= carry
        phase[0] ^= bits[b]
    else:
        raise ValueError(tag)


def swap_lanes(left, right, mask):
    """Exchange the two paths only in columns selected by the mask."""
    for i in range(len(left)):
        delta = (left[i] ^ right[i]) & mask
        left[i] ^= delta
        right[i] ^= delta


def run(n, ops, initial, lanes):
    """Evaluate every normalized measurement branch on the supplied columns.

    M projections contribute a common amplitude 2^(-M/2). Equality is tested
    on both corrected records before they are merged, including their phase.
    """
    require(0 < lanes and len(initial) <= n, "invalid batch")
    full = (1 << lanes) - 1
    require(all(type(v) is int and 0 <= v <= full for v in initial), "invalid plane")
    left = list(initial) + [0] * (n - len(initial))
    phase0 = [0, 0, 0]
    right = phase1 = None
    measured = False
    for pos, (tag, a, b, conditional) in enumerate(ops):
        if conditional:
            require(measured, "conditional without an active measurement")
            act(right, phase1, tag, a, b, full)
            continue
        if measured:
            if left != right or phase0 != phase1:
                raise ValueError(f"record-dependent wires or phase before primitive {pos}")
            right = phase1 = None
            measured = False
        if tag == "measure":
            # Projection must distinguish the two paths. Which path gives
            # outcome one can vary with the basis input in each lane.
            if right is None or (left[b] ^ right[b]) != full:
                raise ValueError(f"invalid projection at primitive {pos}")
            swapped = left[b]
            if swapped:
                swap_lanes(left, right, swapped)
                swap_lanes(phase0, phase1, swapped)
            measured = True
        elif tag == "h":
            if right is None:
                # H|d> = (|0> + (-1)^d |1>) / sqrt(2).
                right = left.copy()
                phase1 = phase0.copy()
                phase1[2] ^= left[b]
                left[b], right[b] = 0, full
            else:
                # Recombination requires opposite target bits and the same
                # exponent modulo four. The sign ratio is the output bit.
                bit = left[b]
                if (bit ^ right[b]) != full or phase0[:2] != phase1[:2]:
                    raise ValueError(f"no exact interference at primitive {pos}")
                right[b] = bit
                if left != right:
                    raise ValueError(f"distinct path coordinates at primitive {pos}")
                left[b] = phase0[2] ^ phase1[2]
                # Keep the phase of the path whose incoming target was zero.
                phase0[2] ^= bit & left[b]
                right = phase1 = None
        else:
            act(left, phase0, tag, a, b, full)
            if right is not None:
                act(right, phase1, tag, a, b, full)
    if measured:
        require(left == right and phase0 == phase1, "record-dependent final wires or phase")
    else:
        require(right is None, "unclosed Hadamard")
    require(not any(phase0), "residual phase")
    return left
