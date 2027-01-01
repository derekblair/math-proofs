"""Serial probes of the first multiplication in empty paired reconstruction.

Compute each cut from the absolute clock. The caller supplies both operands
and the dispatch clock. A single grouped run carries the tape suffixes from
the factor test through the two probes and the final failed dispatch. Only
fresh native reads between cuts can extend physical coverage.
"""
from dataclasses import dataclass
from hashlib import sha256

from check_affine import START, W, packed, seed
from check_affine_focus import seek
from check_column_index import Columns
from check_div_gaps import state
from check_paired_scans import RADIUS
from check_paired_tape import number

ENTRY = 1063773052897491537699116015143854
FIRST = Columns(False, W, 1, 2)
PROBES = (196, 197)
PARTS = 56
# Division restart and digest of each published product log.
PUBLISHED = {
    196: (79, "982ae5b25808dd8ad0d2ac8e01fab2234c0dc9a7c64220232bbfb6c124829f41"),
    197: (81, "41360d592da80b8f6158d2d345c5ced56dba93d084bc06d6fd78715ebaa67446"),
}


def interval(p):
    """From just after the probe up to the window around the failed read."""
    assert p in PROBES
    a = W*W//3 + W//5 + p*W*W + 1
    i, offset = divmod(a-ENTRY, FIRST.stride)
    phase, col = divmod(offset-1, W+1)
    base = ENTRY+i*FIRST.stride+1+phase*(W+1)
    b = base+W-RADIUS
    assert 0 < i < W-2 and phase == p-196 and 2 < col < W-RADIUS
    assert FIRST.word(a-ENTRY) == FIRST.word(b-ENTRY-1) == 793
    assert FIRST.word(b-ENTRY+RADIUS) == 5
    return a, b, i, phase, base


def shape(i, phase, col):
    """One buried factor bit, saved low digits 10, no quotient."""
    f = W-i-1
    h = col if phase else W-col
    t = W-h
    assert f > 1 and h > 0 and t > 2
    return (f, f-1, h, h, h, h, t, t-2, t, t, 0, 0)


def record(p, j, left, right, result):
    return "Product " + " ".join(map(str, (p, j, left, right, *result)))


def expected(p):
    a, b, i, phase, base = interval(p)
    left = a
    for j in range(PARTS):
        right = a + (b-a)*(j+1)//PARTS
        fields = shape(i, phase, right-base)
        yield record(p, j, left, right, (right-left, phase, 793, *fields))+"\n"
        left = right


def decode(lines):
    result = []
    for line in lines:
        left, right, _, phase, _, *fields = map(int, line.split()[3:])
        result.append((left, right, phase, tuple(fields)))
    return result


def completed(checkpoint):
    """Recover only published bytes, for accounting without native work."""
    rows = {}
    for p, (n, digest) in PUBLISHED.items():
        if n <= checkpoint:
            lines = list(expected(p))
            assert sha256("".join(lines).encode("ascii")).hexdigest() == digest
            rows[p] = decode(lines)
    assert tuple(rows) == PROBES[:len(rows)]
    return rows


def receipts(logs):
    """Accept complete logs in order. Never infer an observation from a cut."""
    assert 1 <= len(logs) <= len(PROBES)
    rows = {}
    for p, path in zip(PROBES, logs):
        lines = path.read_bytes().splitlines(keepends=True)
        assert lines == [line.encode("ascii") for line in expected(p)], p
        rows[p] = decode(lines)
    return rows


@dataclass
class Product:
    logs: dict
    launch: object = None
    done: bool = False

    def run(self, start, c, transfer):
        assert not self.done and start == ENTRY and c == FIRST
        assert list(self.logs) == list(PROBES[:len(self.logs)])
        if self.launch:
            assert self.launch.jobs == 1 and self.launch.probe == PROBES[len(self.logs)]
        pc, tapes, clock = START, seed(c.x, c.y, c.w), start
        for p in PROBES:
            a, b, i, phase, base = interval(p)
            pc, tapes, spare = seek(False, pc, tapes, a-clock)
            assert not spare and pc == (("restore",) if phase else ("mul", 0, 0, 0))
            assert tuple(state(tapes)) == shape(i, phase, a-base)
            if self.launch and p == self.launch.probe:
                self.logs[p] = self.launch.scan(pc, tapes, phase, a, b, div=False)
            clock = a
            if p not in self.logs:
                continue
            assert len(self.logs[p]) == PARTS
            for j, (left, right, scan, fields) in enumerate(self.logs[p]):
                assert left == clock and right == a+(b-a)*(j+1)//PARTS and scan == phase
                assert tuple(fields) == shape(i, phase, right-base)
                returned = transfer(pc, tapes, right-left, fields, div=False)
                assert seek(False, pc, tapes, right-left) == (pc, returned, 0)
                clock, tapes = right, returned
            assert clock == b
        pc, tapes, spare = seek(False, pc, tapes, start+c.steps+1-clock)
        assert pc is None and spare == 1
        assert tapes == ((), packed(c.y, W), packed(c.x*c.y, W), (), (), ())
        self.done = True
        return number([(x, n) for x, n, _ in tapes[2]])
