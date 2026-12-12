"""Bit-parallel replay of Op102 with explicit guards, phase and arbitrary test b.

Each input is checked with a deterministic nonconstant accumulator. The
universal quantifier over b is covered by exec_fullK25Ops, not this test.
"""

import argparse
import json
import time
from hashlib import sha256
from pathlib import Path

from .extract import PIN

EXPECTED = "54f84d4834af6a2f14e65f6e686d7d5cc83a39f9b0e55d502a205ad98ff7f947"


def xor_select(q, indexes, v=0):
    for i in indexes:
        v ^= q[i]
    return v


def run(ops, init, full):
    q = init.copy()
    phase = 0
    for index, op in enumerate(ops):
        k = op[0]
        if k == "cx":
            q[op[2]] ^= q[op[1]]
            continue
        if k == "x":
            q[op[1]] ^= full
            continue
        if k == "z":
            phase ^= q[op[1]]
            continue
        if k == "cz":
            phase ^= q[op[1]] & q[op[2]]
            continue
        if k == "hg":
            _, t, pos, neg, const, ls = op
            bad = q[t]
            # Track the exponent modulo 8 in three bit planes. Equal path
            # lengths, zero final toggle and even exponent are essential.
            d = low = mid = high = 0
            for steps, down in ((pos, False), (neg, True)):
                for xc, targets in steps:
                    d ^= xor_select(q, targets, full if xc else 0)
                    borrow = full if down else 0
                    carry = (low ^ borrow) & d
                    high ^= (mid ^ borrow) & carry
                    mid ^= carry
                    low ^= d
            bad |= d ^ xor_select(q, ls, full if const else 0)
            bad |= low
            q[t] = mid
            phase ^= high
        elif k == "unquad":
            _, pairs, lin, t = op
            bad = xor_select(q, lin, q[t])
            for a, b in pairs:
                bad ^= q[a] & q[b]
            q[t] = 0
        else:
            _, a, b, t = op
            product = q[a] & q[b]
            if k == "and":
                bad = q[t]
            elif k == "unand":
                bad = q[t] ^ product
            elif k == "r0":
                bad = product & q[t]
            elif k == "r1":
                bad = product & (q[t] ^ full)
            else:
                raise ValueError(k)
            q[t] ^= product
        if bad:
            raise ValueError(f"guard at op {index} on lane {bad.bit_length() - 1}")
    if phase or q[25:] != init[25:]:
        raise ValueError("relative phase, input or clean workspace mismatch")
    return q[:25]


def add(a, b):
    carry = 0
    result = []
    for x, y in zip(a, b):
        result.append(x ^ y ^ carry)
        carry = (x & y) | ((x ^ y) & carry)
    return result


def planes(data):
    # 32-bit little-endian integers to 25 packed truth vectors, eight
    # adjacent bytes at a time, using arbitrary-width shifts and masks.
    count = len(data) // 4
    mask = lambda byte: int.from_bytes(bytes([byte]) * count, "little")
    m1, m2, m4 = mask(1), mask(3), mask(15)
    for j in range(4):
        word = int.from_bytes(data[j::4], "little")
        for i in range(min(8, 25 - 8 * j)):
            a = (word >> i) & m1
            b = (a | (a >> 7)) & m2
            c = (b | (b >> 14)) & m4
            yield int.from_bytes((c | (c >> 28)).to_bytes(count, "little")[::8], "little")


def grid_replay(ops, table, block=1 << 16):
    if len(table) != (2**23 + 1) * 4:
        raise ValueError("truncated value table")
    full = (1 << block) - 1
    low = [full // ((1 << (1 << j)) + 1) << (1 << j) for j in range(block.bit_length() - 1)]
    for base in range(0, 2**23 + 1, block):
        if base == 2**23:
            x = [int(j == 23) for j in range(25)]
            z = [(int.from_bytes(table[-4:], "little") >> j) & 1 for j in range(25)]
            full = 1
        else:
            x = low + [full if (base >> j) & 1 else 0 for j in range(len(low), 25)]
            z = list(planes(table[4 * base : 4 * (base + block)]))
        for sign in [1, -1]:
            if sign == -1:
                x, z = (add([v ^ full for v in bits], [full] + [0] * 24) for bits in [x, z])
            b = [x[(i + 9) % 25] ^ (full if (0x12C954B >> i) & 1 else 0) for i in range(25)]
            out = run(ops, b + x + [0] * 50, full)
            if out != add(b, z):
                raise ValueError(f"wrong output in block {base}, sign {sign}")


def read_ops(path):
    raw = path.read_bytes()
    if sha256(raw).hexdigest() != EXPECTED:
        raise ValueError("unexpected gate stream")
    return [json.loads(line) for line in raw.splitlines()]


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("ops", type=Path)
    p.add_argument("out", type=Path)
    args = p.parse_args()
    ops = read_ops(args.ops)
    table = (args.out / "values.bin").read_bytes()
    t = time.perf_counter()
    grid_replay(ops, table)
    report = dict(
        pin=PIN,
        ops_sha256=EXPECTED,
        macros=len(ops),
        positive_le32_sha256=sha256(table).hexdigest(),
        signed_inputs=16777217,
        accumulators_per_input=1,
        seconds=time.perf_counter() - t,
    )
    (args.out / "replay.json").write_text(json.dumps(report, indent=2) + "\n")
    print(report)
