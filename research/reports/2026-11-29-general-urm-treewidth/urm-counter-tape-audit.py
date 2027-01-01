"""Replay a marked bit-serial ripple and compare the table readers.

Each push or pop costs one transfer and one move. Only the two marker
loops test bits. The Python arithmetic and suffix checks are external.
"""
from collections import Counter, deque
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path
from unittest.mock import patch


spec = spec_from_file_location("frames", Path(__file__).with_name("urm-table-scan-audit.py"))
frames = module_from_spec(spec)
spec.loader.exec_module(frames)


class Tape:
    def __init__(self):
        self.work = self.gates = 0

    def push(self, stack, bit):
        stack.appendleft(bit)
        self.work += 2

    def pop(self, stack):
        self.work += 2
        return stack.popleft()

    def marked(self, stack):
        self.work += 1
        return self.pop(stack)

    def forward(self, left, right, scratch, carry):
        while self.marked(left):
            a, b = self.pop(left), self.pop(right)
            p = a ^ b
            self.push(scratch, p ^ carry)
            self.push(scratch, 1)
            carry = (a & b) | (p & carry)
            self.gates += 5
        return carry

    def restore(self, scratch, out):
        while self.marked(scratch):
            self.push(out, self.pop(scratch))


def execute(x, y, carry, tails, *, raw_zero=False):
    d = len(x)
    assert len(y) == d
    if not d and not raw_zero:
        return (), carry, 0, 0
    left, right, scratch, out = stacks = tuple(map(deque, tails))
    op = Tape()
    if raw_zero:
        assert d == 0
        left.appendleft(0)  # The core receives its input stop already in place.
    else:
        op.push(left, 0)
        for a, b in zip(reversed(x), reversed(y), strict=True):
            op.push(left, a)
            op.push(left, 1)
            op.push(right, b)
        assert op.work == 6*d+2

    start = op.work
    op.push(scratch, 0)
    high = op.forward(left, right, scratch, carry)
    assert op.work-start == 2+11*d+3
    mid = op.work
    op.restore(scratch, out)
    assert op.work-mid == 7*d+3 and op.work-start == 18*d+8
    result = tuple(op.pop(out) for _ in range(d))
    assert tuple(map(tuple, stacks)) == tails
    assert op.gates == 5*d
    if d:
        assert op.work == 26*d+10 <= 8*op.gates
    else:
        assert op.work == 8
    return result, high, op.gates, op.work


def exhaustive():
    stats = Counter()
    tails = list(product(((), (0,), (1, 0, 1)), repeat=4))
    for d in range(8):
        words = [tuple((n >> i) & 1 for i in range(d)) for n in range(1 << d)]
        for a, b, c in product(range(1 << d), range(1 << d), range(2)):
            stats["inputs"] += 1
            high, low = divmod(a+b+c, 1 << d)
            choices = tails if d <= 2 else [tails[stats["inputs"] % len(tails)]]
            for suffixes in choices:
                args = words[a], words[b], c, suffixes
                got = execute(*args)
                assert got[:3] == (words[low], high, 5*d)
                if d == 0:
                    assert got[3] == 0 and execute(*args, raw_zero=True) == ((), c, 0, 8)
                    stats["bypass"] += 1
                stats.update(cases=1, gates=got[2], extra=got[3])
    print("Counter buses", stats)


def exercise(b, u, v):
    """Regenerate two identical marked rows, then try a hit and a miss."""
    width = frames.admission.row_width(b, v, (7*b+1).bit_length())
    bits = bytes((i+u) % 2 for i in range(width))
    tags, reads, probes = Counter(), Counter(), Counter()
    row = frames.output_tags(b, u, v, bits, tags)
    suffix = b"\1\0\0\1"
    data = (b"\1"+row)*2+b"\0"+suffix
    records = list(frames.checked_records(b, data, reads))
    assert [r[:3] for r in records] == [(u, v, bits)]*2
    assert data[reads["reads"]:] == suffix
    for key in (row, row[:-1]):
        held, query = bytearray(), deque(key)
        hit, pos = frames.probe_record(b, data, 0, held, query, probes)
        assert hit == (key == row) and held == data[:pos] and bytes(query) == key
    return tags, reads, probes


def replay():
    stats = Counter()
    original = frames.ripple
    tails = ((1, 0), (), (1, 1, 0), (0, 1))

    def serial(x, y):
        result, high, gates, extra = execute(x, y, 0, tails)
        assert (result, high, gates) == original(x, y)
        stats.update(calls=1, gates=gates, extra=extra)
        return result, high, gates

    for b in range(4):
        for u, v in product(range(3*b+1), repeat=2):
            expected = exercise(b, u, v)
            before = stats["gates"]
            with patch.object(frames, "ripple", serial):
                tags, reads, probes = exercise(b, u, v)
            assert (tags, reads, probes) == expected
            assert stats["gates"]-before == tags["gates"]+reads["gates"]+probes["width gates"]
            stats.update(frames=1, records=2, probes=2)
    assert stats["extra"] <= 8*stats["gates"]
    print("Counter table replay", stats)


if __name__ == "__main__":
    exhaustive()
    replay()
