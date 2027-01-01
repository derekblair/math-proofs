"""Seed two unary stacks and generate the low digits of each width literal.

Compare both scratch stacks after every round. In the table replay only
the two constant suppliers change. The readers and adders are shared.
"""
from collections import Counter, deque
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path
from unittest.mock import patch


spec = spec_from_file_location("frames", Path(__file__).with_name("urm-table-scan-audit.py"))
frames = module_from_spec(spec)
spec.loader.exec_module(frames)


def literal(blocks, n, h, stats):
    """Emit one low bit per pass. Leave the last quotient on its stack."""
    tails = ((1, 1, 0), (0, 1))
    stacks = tuple(map(deque, tails))
    source, target = stacks
    source.appendleft(0)
    work = 2
    for size in blocks:
        for _ in range(size):
            source.appendleft(1)
            work += 2
    assert tuple(source) == (1,)*n+(0,)+tails[0] and work == 2*(n+1)
    bits = []
    for i in range(h):
        start = work
        target.appendleft(0)
        work += 2
        parity = 0
        while True:
            work += 3
            if not source.popleft():
                break
            parity ^= 1
            if not parity:
                target.appendleft(1)
                work += 2
            assert len(source)+len(target) <= n+2+sum(map(len, tails))
        bits.append(parity)
        work += 2
        source, target = target, source
        q = n >> (i+1)
        assert tuple(source) == (1,)*q+(0,)+tails[(i+1) % 2]
        assert tuple(target) == tails[i % 2]
        assert work-start == 3*((n >> i)+1)+2*(q+1)+2
    assert bits == [(n >> i) & 1 for i in range(h)]
    assert len(source)-1-len(tails[h % 2]) == n >> h
    limit = 2*(n+1)+h*(5*n+7)
    assert work <= limit
    stats.update(literals=1, rounds=h, work=work, limit=limit, residual=(n >> h) > 0)
    return bits


def bank(b, h, stats):
    d = (7*b+1).bit_length()
    base = literal((2+d,)*b, b*(2+d), h, stats)
    stride = literal((1, d, d, d), 1+3*d, h, stats)
    return base, stride


def widths():
    stats = Counter()
    for b in [*range(65), 127, 128, 129, 255, 256, 257]:
        h = frames.keys.key_limit(b).bit_length()
        for k in range(h+2):
            base, stride = bank(b, k, stats)
            if not k:
                assert base == stride == []
            if b == 0 and k == h:
                # No occurrence can be live. The stride 4 truncates to zero.
                assert base == stride == [0, 0]
        stats["capacities"] += 1
    print("Unary width literals", stats)


def read(b, rows):
    tail = b"\1\0\1"
    data = b"".join(b"\1"+row for row in rows)+b"\0"+tail
    counts = Counter()
    got = list(frames.checked_records(b, data, counts))
    assert [frames.tagged(u, v, bits) for u, v, bits, _ in got] == rows
    assert data[counts["reads"]:] == tail
    return got, counts


def replay():
    stats = Counter()
    original = frames.admission.wires
    for b in range(7):
        d = (7*b+1).bit_length()
        h = frames.keys.key_limit(b).bit_length()
        local = Counter()
        base, stride = bank(b, h, local)
        uses = Counter()

        def supply(w, x):
            if w != h:
                return original(w, x)
            if x == b*(2+d):
                uses["base"] += 1
                return base
            assert x == 1+3*d
            uses["stride"] += 1
            return stride

        rows = []
        gates = 0
        for u, v in product(range(3*b+1), repeat=2):
            k = frames.admission.row_width(b, v, d)
            bits = bytes((i+v) % 2 for i in range(k))
            rows.append(frames.tagged(u, v, bits))
            gates += 5*h*(v+k+1)
        expected = read(b, rows)
        with patch.object(frames.admission, "wires", supply):
            actual = read(b, rows)
        assert actual == expected and actual[1]["length gates"] == gates
        assert uses["base"] == uses["stride"] == len(rows)
        stats.update(local)
        stats.update(rows=len(rows), width_gates=gates, carry_tests=actual[1]["carry tests"],
                     unshared=len(rows)*local["work"], allowance=len(rows)*local["limit"])
    assert stats["unshared"] <= stats["allowance"]
    print("Generated width replay", stats)


if __name__ == "__main__":
    widths()
    replay()
