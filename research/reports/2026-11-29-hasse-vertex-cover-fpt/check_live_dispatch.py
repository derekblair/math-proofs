"""Carry the empty paired model's live registers through all 196 probes.

The signed caller supplies the actual tapes. Start the unsigned interpreter
only once per division and resume it from every returned cut. This is a
grouped Python check, with no credit for individual observations.
With --initial or --native, advance selected probes from logged returns.
The logs must contain whole probes in order. Check each transfer on the
live tapes and carry the returned state into the next instruction.
With --point, split the first move on its logged cuts before later calls.
With --copy, follow the next fork and restores after a complete point log.
With --run-probe, dispatch one later probe from its live entry.
Use --product for logged probes of the first multiplication, or
--run-probe 196 or 197 for the next serial product scan.
With --jobs 1 every native request uses the preceding return. With
multiple jobs the slices use calculated offsets within the scan.
Both share control. Only new native reads can add coverage.
"""
from argparse import ArgumentParser
from collections import deque
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path
import subprocess

from check_affine import START, W, band, column
from check_affine_focus import seek
from check_div_gaps import record, state
from check_empty_clock import prices
from check_paired_front import front
from check_paired_full import Paired, reconstruction
from check_paired_samples import sweep
from check_paired_tape import tape
from check_probe_slices import address, cuts
import check_point_copy as point_copy
import check_point_move as point_move
import check_product_probe as product_probe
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


def transfer(pc, tapes, length, fields, *, div=True):
    """Apply one stable scan, retaining every suffix from the live caller."""
    assert length > 0 and len(tapes) == 6 and len(fields) == 12
    assert all(tapes[:5]) and bool(tapes[5]) == div
    target, reads, writes = column(div, pc, tapes)
    assert target == pc and (reads, writes) in (
        ((1, 2), ((3, 0), (4, 0))), ((3, 4), ((1, 0), (2, 0))))
    result = []
    for k, tape in enumerate(tapes):
        if not div and k == 5:
            assert not tape and tuple(fields[10:]) == (0, 0)
            result.append(())
            continue
        bit, n, stride = tape[0]
        assert bit == stride == 0 and n > 0
        delta = int((k, 0) in writes) - int(k in reads)
        height, zeros = fields[2*k:2*k+2]
        assert zeros == n + delta*length and zeros > 0
        assert height == zeros + sum(size for _, size, _ in tape[1:])
        result.append(((0, zeros, 0),) + tape[1:])
    return tuple(result)


@dataclass
class NativeProbe:
    probe: int
    exe: Path
    jobs: int
    log: Path
    prefix: Path | None = None

    def scan(self, pc, tapes, phase, start, end, *, div=True):
        """Consume each return on the live stack before issuing the next serial request."""
        if not __debug__:
            raise RuntimeError("enable assertions")
        if div:
            check_file(pc, tapes, phase, tuple(state(tapes)))
        else:
            assert self.jobs == 1 and self.probe in product_probe.PROBES
            assert phase == self.probe-196 and pc == (("restore",) if phase else ("mul", 0, 0, 0))
            assert band(False, pc, tapes, 0, True)[2] == (793, 1, 0)
        parts = 56
        target, reads, writes = column(div, pc, tapes)
        assert target == pc and len(reads) == len(writes) == 2
        assert all(bit == 0 for _, bit in writes)
        assert parts <= end-start < min(tapes[k][0][1] for k in reads)
        positions = [start+(end-start)*j//parts for j in range(parts+1)]

        def issue(j, entry):
            a, b = positions[j:j+2]
            request = (b-a, phase, *reads, *(k for k, _ in writes), 793, *state(entry), -1, -1)
            raw = subprocess.check_output([self.exe.resolve()], input=" ".join(map(str, request))+"\n",
                                          text=True)
            return tuple(map(int, raw.split()))

        def independent(j):
            label, entry, spare = seek(div, pc, tapes, positions[j]-start)
            assert label == pc and not spare
            return entry, issue(j, entry)

        rows = []
        current = tapes

        def accept(j, result):
            nonlocal current
            a, b = positions[j:j+2]
            assert result[:3] == (b-a, phase, 793) and len(result) == 15
            current = transfer(pc, current, b-a, result[3:], div=div)
            rows.append((a, b, phase, result[3:]))
            if not div:
                return product_probe.record(self.probe, j, a, b, result)
            return record((self.probe, j, a, b), result)

        if self.prefix is not None:
            assert self.jobs == 1
            with self.prefix.open("rb") as saved:
                for j, raw in enumerate(saved):
                    assert j < parts
                    result = tuple(map(int, raw.split()[5:]))
                    expected = accept(j, result)
                    assert raw == (expected+"\n").encode("ascii")
            assert rows

        with self.log.open("x", encoding="ascii") as out, ThreadPoolExecutor(self.jobs) as pool:
            if self.jobs == 1:
                for j in range(len(rows), parts):
                    print(accept(j, issue(j, current)), file=out, flush=True)
            else:
                for j, (entry, result) in enumerate(pool.map(independent, range(parts))):
                    assert entry == current
                    print(accept(j, result), file=out, flush=True)
        return rows


def follow(k, clock, tapes, records, native=None, launch=None):
    """The clock and six complete tapes come from the seven setup scans."""
    start, pc = clock, START
    for p in range(4*k, 4*k+4):
        a, b, expected, _, phase = address(p)
        assert start == expected and clock < a
        replies = (native or {}).get(p)
        for j, (pos, fields) in enumerate(cuts(p, 56 if p % 4 else 32)):
            assert clock < pos
            if j and replies is not None:
                left, right, scan, returned = replies[j-1]
                assert (left, right, scan) == (clock, pos, phase)
                tapes = transfer(pc, tapes, pos-clock, returned)
            else:
                pc, tapes, spare = seek(True, pc, tapes, pos-clock)
                assert spare == 0
            check_file(pc, tapes, phase, fields)
            if not j and launch and launch.probe == p:
                assert p % 4 and pos == a and replies is None
                replies = launch.scan(pc, tapes, phase, a, b)
                assert len(replies) == 56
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
    def __init__(self, initial, hist, native=None, launch=None):
        self.launch = launch
        self.native = native
        super().__init__(initial)
        self.hist = hist
        self.calls = []
        self.records = []
        self.unsigned = 0
        self.sampling = True
        self.product = None

    def clock(self):
        return sum(self.hist.values()) + self.unsigned

    def columns(self, div, w, a, b):
        if self.product and not self.product.done:
            assert not self.sampling and not div
            c = product_probe.Columns(div, w, a, b)
            value = self.product.run(self.clock(), c, transfer)
            self.unsigned += c.steps
            return None, value
        return super().columns(div, w, a, b)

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
        end, returned = follow(len(self.calls), start, tapes, self.records, self.native, self.launch)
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


class PointLive(Live):
    """Check the point and moveWord receipts on the caller's own tapes."""

    def __init__(self, initial, hist, native, launch, rows, *, width=W):
        super().__init__(initial, hist, native, launch)
        self.width = width
        self.stop, _ = point_move.receipts(rows, width)
        self.pending = deque(tuple(map(int, row.split()[1:])) for row in rows)

    def issue(self, tree, n=1):
        if not self.pending or self.clock() < point_move.START:
            return super().issue(tree, n)
        point, moves = point_move.instructions()[-2:]
        while n and self.pending:
            left, right, word, *returned = self.pending.popleft()
            assert left == self.clock() and 0 < right-left <= n
            pos = left-point_move.START
            if pos == 0:
                assert tree == point and self.s["point"] == [(1, 49)] and not self.s["save"]
            else:
                assert tree == moves[int(pos > self.width+1)]
            for k, height in zip(point_move.KEYS, point_move.heights(self.width, pos), strict=True):
                assert self.s[k] == ([(0, height)] if height else [])
            count = self.hist[word]
            branch = super().issue(tree, right-left)
            assert branch is (word != 5) and self.hist[word]-count == right-left
            assert self.clock() == right
            for k, height in zip(point_move.KEYS, returned, strict=True):
                assert self.s[k] == ([(0, height)] if height else [])
            assert self.s["point"] == [(1, 48)] and self.s["save"] == [(1, 1)]
            n -= right-left
        # A partial last move leaves the rest of the same loop to the
        # grouped interpreter with the tapes at the logged boundary.
        return super().issue(tree, n) if n else branch


class CopyLive(PointLive):
    """Follow copyWord from the last live moveWord return, including buried ones."""

    def __init__(self, initial, hist, native, launch, point, copy, *, width=W):
        super().__init__(initial, hist, native, launch, point, width=width)
        assert self.stop == 2*width+3
        self.copy_stop, _ = point_copy.receipts(copy, width)
        self.copy_rows = deque(tuple(map(int, row.split()[1:])) for row in copy)

    def issue(self, tree, n=1):
        if self.pending or not self.copy_rows:
            return super().issue(tree, n)
        while n and self.copy_rows:
            left, right, word, *returned = self.copy_rows.popleft()
            pos = left-point_copy.START
            assert self.clock() == point_move.START+self.stop+pos and 0 < right-left <= n
            assert tree == point_copy.instructions()[pos//(self.width+1)]
            point_copy.check(self, self.width, pos)
            count = self.hist[word]
            branch = super().issue(tree, right-left)
            assert branch is (word != 5) and self.hist[word]-count == right-left
            assert [self.size(k) for k in point_copy.KEYS] == returned
            assert self.s["a"] == [(0, self.width)]
            point_copy.check(self, self.width, right-point_copy.START)
            n -= right-left
        return super().issue(tree, n) if n else branch


def replay(native=None, launch=None, point=None, copy=None, *, product=None):
    if not __debug__:
        raise RuntimeError("enable assertions")
    hist, initial, finish = front()
    if launch:
        assert 0 <= launch.probe < 196 and launch.probe % 4 and launch.probe not in (native or {})
    if copy is not None:
        assert point is not None
        machine = CopyLive(initial, hist, native, launch, point, copy)
    elif point is not None:
        machine = PointLive(initial, hist, native, launch, point)
    else:
        machine = Live(initial, hist, native, launch)
    sweep(machine)
    if copy is not None:
        assert not machine.copy_rows
    if point is not None:
        assert not machine.pending
    assert len(machine.calls) == 49 and len(machine.records) == 9800
    machine.sampling = False
    machine.product = product
    machine.run(reconstruction())
    assert not product or product.done
    machine.hist.update(finish(machine.s))
    assert machine.clock() == prices(0)[0]
    return machine


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--save", type=Path, help="new file for live return records")
    parser.add_argument("--point", type=Path, help="serial log from check_point_move.py")
    parser.add_argument("--copy", type=Path, help="copyWord log after the complete point move")
    parser.add_argument("--initial", type=Path, nargs="+", help="logs of complete first probes")
    parser.add_argument("--native", type=Path, nargs="+", help="logs of complete later probes")
    parser.add_argument("--product", type=Path, nargs="+", help="complete product logs from probe 196")
    parser.add_argument("--run-probe", type=int, help="execute one later global probe from the live caller")
    parser.add_argument("--exe", type=Path, help="check_div_gap executable")
    parser.add_argument("--log", type=Path, help="new native log, one line per validated return")
    parser.add_argument("--jobs", type=int, default=1, help="one for serial handoff, more for independent cuts")
    parser.add_argument("--after-prefix", type=Path, help="validate saved serial cuts and log only the suffix")
    args = parser.parse_args()
    native = {}
    for initial, paths in [(True, args.initial), (False, args.native)]:
        if paths:
            lines = (line for path in paths for line in path.read_text().splitlines())
            native.update(native_rows(lines, initial=initial))
    logs = product_probe.receipts(args.product) if args.product else {}
    product = product_probe.Product(logs) if logs else None
    launch = None
    if args.run_probe is not None:
        p = args.run_probe
        if p in product_probe.PROBES:
            if p != 196+len(logs) or args.jobs != 1:
                parser.error("product probes require consecutive logs from 196 and --jobs 1")
        elif not (0 < p < 196 and p % 4 and p not in native):
            parser.error("choose a later probe absent from the input logs")
        if not (args.exe and args.exe.is_file() and args.log and 1 <= args.jobs <= 56):
            parser.error("provide --exe, --log and 1 to 56 workers")
        if args.log.exists() or args.log == args.save:
            parser.error("the native log requires a new, distinct path")
        if args.after_prefix and args.jobs != 1:
            parser.error("--after-prefix requires serial handoff with --jobs 1")
        launch = NativeProbe(p, args.exe, args.jobs, args.log, args.after_prefix)
        if p in product_probe.PROBES:
            product = product_probe.Product(logs, launch)
            launch = None
    elif args.exe or args.log or args.jobs != 1 or args.after_prefix:
        parser.error("--exe, --log, --after-prefix and --jobs require --run-probe")
    point = args.point.read_bytes().splitlines(keepends=True) if args.point else None
    if args.copy and not point:
        parser.error("--copy requires a completed --point log")
    copy = args.copy.read_bytes().splitlines(keepends=True) if args.copy else None
    m = replay(native, launch, point, copy, product=product)
    if product:
        print("Checked first product with", sum(map(len, logs.values())), "returns from probes", *logs)
    if copy:
        print("Checked", len(copy), "copy rows through", point_copy.START+m.copy_stop, "exclusive")
    if point:
        print("Checked", len(point), "point rows through", point_move.START+m.stop, "exclusive")
    if launch:
        print("Checked probe", launch.probe, "in 56 slices from the live caller,",
              "serial" if launch.jobs == 1 else "parallel",
              "with saved prefix" if launch.prefix else "with all new returns")
    if native:
        print("Used", sum(map(len, native.values())), "logged returns from probes", *sorted(native))
    for k, call in enumerate(m.calls):
        print("Sample", k, *call)
    print("Returned", len(m.records), "slices. First halt", m.clock())
    if args.save:
        with args.save.open("x", encoding="ascii") as f:
            print(*m.records, sep="\n", file=f)
