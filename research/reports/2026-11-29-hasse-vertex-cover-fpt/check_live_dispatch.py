"""Carry the empty paired model's live registers through all 196 probes.

The signed caller supplies the actual tapes. Start the unsigned interpreter
only once per division and resume it from every returned cut. This is a
grouped Python check, with no credit for individual observations.
With --initial or --native, advance selected probes from logged returns.
The logs must contain whole probes in order. Check each transfer on the
live tapes and carry the returned state into the next instruction.
"""
from argparse import ArgumentParser
from pathlib import Path

from check_affine import START, W, band, column
from check_affine_focus import seek
from check_div_gaps import state
from check_empty_clock import prices
from check_paired_front import front
from check_paired_full import Paired, reconstruction
from check_paired_samples import sweep
from check_paired_tape import tape
from check_probe_slices import address, cuts
from check_width import primitive


def check_file(pc, tapes, phase, fields):
    labels = (("cmp", 0, 0, 0), ("restore", 0, 0), ("sub", 0, 0, 0), ("restore",))
    assert pc == labels[phase] and len(tapes) == 6 and len(fields) == 12
    for k, t in enumerate(tapes):
        h, z = fields[2*k:2*k+2]
        suffix = ((1, 1, 0),) if k in (0, 3) else ()
        assert h == z+len(suffix) and z > 0 and t == ((0, z, 0),)+suffix
    assert band(True, pc, tapes, 0, True)[2] == (793, 1, 0)


def native_rows(lines, *, initial=False):
    """First-probe logs use sample IDs. Later logs use global probe IDs."""
    parts = 32 if initial else 56
    rows = {}
    last = -1
    for line in lines:
        label, *data = line.split()
        p, j, left, right, length, phase, word, *fields = map(int, data)
        if initial:
            p *= 4
        assert label == "Division" and 0 <= p < 196 and (initial or p % 4)
        if p != last:
            assert p > last and (last < 0 or len(rows[last]) == parts)
            rows[p] = []
            last = p
        assert j == len(rows[p]) < parts and right-left == length > 0 and word == 793
        assert len(fields) == 12
        rows[p].append((left, right, phase, fields))
    assert rows and len(rows[last]) == parts
    return rows


def transfer(pc, tapes, length, fields):
    """Apply one stable scan, retaining every suffix from the live caller."""
    target, reads, writes = column(True, pc, tapes)
    assert target == pc and (reads, writes) in (
        ((1, 2), ((3, 0), (4, 0))), ((3, 4), ((1, 0), (2, 0))))
    result = []
    for k, tape in enumerate(tapes):
        bit, n, stride = tape[0]
        assert bit == stride == 0 and n > 0
        delta = int((k, 0) in writes) - int(k in reads)
        height, zeros = fields[2*k:2*k+2]
        assert zeros == n + delta*length and zeros > 0
        assert height == zeros + sum(size for _, size, _ in tape[1:])
        result.append(((0, zeros, 0),) + tape[1:])
    return tuple(result)


def follow(k, clock, tapes, records, native=None):
    """The clock and six complete tapes come from the seven setup scans."""
    start, pc = clock, START
    for p in range(4*k, 4*k+4):
        a, b, expected, _, phase = address(p)
        assert start == expected and clock < a
        for j, (pos, fields) in enumerate(cuts(p, 56 if p % 4 else 32)):
            assert clock < pos
            if j and native and p in native:
                left, right, scan, returned = native[p][j-1]
                assert (left, right, scan) == (clock, pos, phase)
                tapes = transfer(pc, tapes, pos-clock, returned)
            else:
                pc, tapes, spare = seek(True, pc, tapes, pos-clock)
                assert spare == 0
            check_file(pc, tapes, phase, fields)
            if j:
                row = (p, j-1, clock, pos, pos-clock, phase, 793, *state(tapes))
                records.append("ProbeReturn " + " ".join(map(str, row)))
            clock = pos
        assert clock == b
    # Offer one extra instruction so an early or late failed dispatch fails.
    limit = start + W*(4*W+5) + 2
    pc, tapes, spare = seek(True, pc, tapes, limit-clock)
    assert pc is None and spare == 1
    return limit-spare, tapes


class Live(Paired):
    def __init__(self, initial, hist, native=None):
        self.native = native
        super().__init__(initial)
        self.hist = hist
        self.calls = []
        self.records = []
        self.unsigned = 0
        self.sampling = True

    def clock(self):
        return sum(self.hist.values()) + self.unsigned

    def arithmetic(self, op, u):
        if not self.sampling or op != "divFlow":
            return super().arithmetic(op, u)
        x, y, out, f, s, r, q = (u[name] for name in "lhs rhs out factor saved result quo".split())
        regs = f, y, out, s, r, q
        assert len({x, *regs}) == 7 and not any(self.s[key] for key in (out, f, s, r, q))
        assert self.s[x] == self.s[y] == tape(1, W)
        before = self.clock()
        for src in (x, y):
            self.run(primitive("moveAll", src, s))
            assert self.top(s) is False
            self.run(primitive("moveAll", s, src))
        self.run(primitive("moveAll", x, f))
        while self.s[y]:
            bit, n = self.s[y][0]
            self.pop(y, n)
            self.push(s, bit, n)
            self.push(out, 0, n)
            self.emit(((6+bit)*5+3+bit)*5+3, n)
        self.emit(5)
        self.run(primitive("moveAll", s, y))
        start = self.clock()
        assert start-before == 7*(W+1) and not self.s[x]
        tapes = tuple(tuple((b, n, 0) for b, n in self.s[key]) for key in regs)
        end, returned = follow(len(self.calls), start, tapes, self.records, self.native)
        self.unsigned += end-start
        for key, t in zip(regs, returned, strict=True):
            assert all(d == 0 for _, _, d in t)
            self.s[key] = [(b, n) for b, n, _ in t]
        assert self.s[y] == self.s[q] == tape(1, W) and self.s[out] == tape(0, W)
        self.run(primitive("dropAll", y))
        self.run(primitive("dropAll", out))
        self.run(primitive("moveWord", q, out, s))
        assert self.clock()-end == 4*(W+1) and self.s[out] == tape(1, W)
        assert not any(self.s[key] for key in (x, y, f, s, r, q))
        self.calls.append((before, start, end, self.clock()))


def replay(native=None):
    if not __debug__:
        raise RuntimeError("enable assertions")
    hist, initial, finish = front()
    machine = Live(initial, hist, native)
    sweep(machine)
    assert len(machine.calls) == 49 and len(machine.records) == 9800
    machine.sampling = False
    machine.run(reconstruction())
    machine.hist.update(finish(machine.s))
    assert machine.clock() == prices(0)[0]
    return machine


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--save", type=Path, help="new file for live return records")
    parser.add_argument("--initial", type=Path, nargs="+", help="logs of complete first probes")
    parser.add_argument("--native", type=Path, nargs="+", help="logs of complete later probes")
    args = parser.parse_args()
    native = {}
    for initial, paths in [(True, args.initial), (False, args.native)]:
        if paths:
            lines = (line for path in paths for line in path.read_text().splitlines())
            native.update(native_rows(lines, initial=initial))
    m = replay(native)
    if native:
        print("Used", sum(map(len, native.values())), "logged returns from probes", *sorted(native))
    for k, call in enumerate(m.calls):
        print("Sample", k, *call)
    print("Returned", len(m.records), "slices. First halt", m.clock())
    if args.save:
        with args.save.open("x", encoding="ascii") as f:
            print(*m.records, sep="\n", file=f)
