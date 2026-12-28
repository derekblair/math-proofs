"""Replay the six-head product and the arithmetic of both cell outputs.

The product is checked against integers. Compare each complete core with
the earlier serial implementation before the enclosing interpreter checks
the records. Counters and expected dimensions belong only to the harness.
"""
from collections import Counter, deque
from functools import partial
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path
from unittest.mock import patch

spec = spec_from_file_location("decision", Path(__file__).with_name("urm-decision-audit.py"))
decision = module_from_spec(spec)
spec.loader.exec_module(decision)
files, index, raw = decision.files, decision.index, decision.raw
gate, cells, ports, Head = decision.gate, decision.cells, decision.ports, raw.Head


class Mill:
    def __init__(self):
        self.acc, self.digits, self.saved, self.out = (Head() for _ in range(4))
        for i, h in enumerate((self.acc, self.digits, self.saved, self.out)):
            h.free.extend([i % 2]*(i+1))

    def step(self):
        """One dispatch. Return the observed work and action count excluding dispatch."""
        if self.phase == "load":
            y = self.src.get()
            if y is None:
                self.phase = "seed"
                return 1, 1
            self.digits.put(y)
            return 5, 2
        if self.phase in ("seed", "row"):
            x = self.base.get()
            if x is None:
                self.phase = "back"
                return 1, 1
            if self.phase == "seed":
                self.saved.put(x)
                self.out.put(0)
                return 7, 3
            z = self.acc.get()
            assert z is not None
            a, self.high = adder(z, z, self.high)
            b, self.low = adder(a, self.digit & x, self.low)
            self.saved.put(x)
            self.out.put(b)
            return 21, 15
        if self.phase == "back":
            x = self.saved.get()
            if x is None:
                self.phase = "pick"
                return 1, 1
            z = self.out.get()
            assert z is not None
            self.base.put(x)
            self.acc.put(z)
            return 10, 4
        if self.phase == "pick":
            self.digit = self.digits.get()
            if self.digit is None:
                self.phase = "clear"
                return 1, 1
            self.phase = "row"
            self.low = self.high = 0
            return 3, 1
        assert self.phase == "clear"
        if self.base.get() is None:
            self.phase = "halt"
            return 1, 1
        return 3, 1

    def times(self, x, y, stats, *, prefixes=False):
        assert not any(h.live for h in (self.acc, self.digits, self.saved, self.out))
        self.base, self.src, self.phase = x, y, "load"
        heads = x, y, self.digits, self.acc, self.saved, self.out
        initial = cells(*heads)
        d, r = len(x.live), len(y.live)
        a, b = gate.value(x.live), gate.value(y.live)
        work = steps = atoms = 0
        limit = 2*d*r+3*d+4*r+5
        while self.phase != "halt":
            w, j = self.step()
            work += w+1
            steps += 1
            atoms += j+1
            assert steps <= limit
            if prefixes:
                assert cells(*heads) <= initial+3*d+r
        assert not any(h.live for h in (x, y, self.digits, self.saved, self.out))
        assert list(self.acc.live) == list(gate.wires(d, (a*b) % (1 << d)))
        assert steps == limit and atoms == 21*d*r+11*d+9*r+10
        assert work == 33*d*r+23*d+14*r+10
        if d == r and d:
            assert work <= 60*d*r+21*d+18*r+6
        assert cells(*heads) <= initial+3*d+r
        stats.update(products=1, unequal=d != r, zero_width=min(d, r) == 0,
                     overflow=a*b >= 1 << d, dispatches=steps, gates=11*d*r,
                     actions=atoms, work=work)
        # Hand off the output head. Keep both scratch heads and the reversed digit tape.
        z, self.acc = self.acc, Head()
        return z, work


def adder(a, b, c):
    p = a ^ b
    return p ^ c, (a & b) | (p & c)


def small():
    stats, machine = Counter(), Mill()
    for d, r in product(range(7), repeat=2):
        for a, b in product(range(1 << d), range(1 << r)):
            x, y = (decision.head(gate.wires(w, v)) for w, v in ((d, a), (r, b)))
            output, _ = machine.times(x, y, stats, prefixes=True)
            assert not x.live and not y.live
            ports.drain(output)
            machine.acc = output
    print("Six-head products with stale cells", stats)


class Core:
    def __init__(self):
        self.stats = Counter()
        self.mill = Mill()
        self.tmp = Head()

    def copy(self, x, bias=False):
        y, p = ports.fork(x, lambda last, bit: last if bias else bit, self.stats, used=True)
        self.work += p
        return y

    def pair(self, op, x, y, a=0, b=0):
        assert not self.tmp.live
        p = {"add": 5, "joint": 7, "mux": 3, "compare": 6}[op]
        carry = int(op == "compare")
        while (u := x.get()) is not None:
            v = y.get()
            assert v is not None
            if op == "mux":
                z = v ^ (a & (u ^ v))
            else:
                if op == "joint":
                    u &= a
                    v &= b
                elif op == "compare":
                    v ^= 1
                z, carry = adder(u, v, carry)
            self.tmp.put(z)
            self.work += 9+p
        assert not y.live
        self.work += 1+files.turn(self.tmp, x)
        if op == "compare":
            self.work += ports.drain(x)
            return carry
        return x

    def operate(self, left, right, totals):
        l, w, x = left
        r, v, y = right
        s, d = len(w), len(x)
        ref = raw.serial.Tapes().both([l, *w, *x], [r, *v, *y], s, d)
        self.work = 0
        w, v, x, y = map(Head, (w, v, x, y))
        f, g = Head(deque([l])), Head(deque([r]))
        l, r = f.get(), g.get()
        f.put(l & r)
        g.put(l | r)
        self.work += 12
        total = self.pair("add", self.copy(w), self.copy(v))
        ps = self.pair("add", total, self.copy(total, True))
        a = self.pair("compare", self.copy(w), self.copy(v))
        b = self.pair("compare", self.copy(v), self.copy(w))
        top = self.pair("mux", self.copy(w), self.copy(v), a)
        bs = self.pair("mux", self.pair("mux", top, v, l), w, r)
        pc, paid = self.mill.times(self.copy(x), self.copy(y), self.stats)
        self.work += paid
        mid = self.pair("joint", self.copy(x), self.copy(y), a, b)
        bc = self.pair("mux", self.pair("mux", mid, y, l), x, r)
        assert self.work == 33*d*d+164*d+297*s+83
        assert self.work <= 2*(60*d*d+155*d+260*s+83)
        self.stats.update(core_work=self.work)
        totals["cores"] += 1
        result = raw.pack(f.live[0], ps.live, pc.live), raw.pack(g.live[0], bs.live, bc.live)
        assert tuple(map(list, result)) == ref
        return result


def sessions():
    core = Core()
    with patch.object(raw, "operate", core.operate), patch.object(raw, "play", files.play):
        raw.arbitrary()
        raw.assembled()
    print("Program cores", core.stats)
    core.stats.clear()

    def session(channels, rank, value, selected, totals):
        before = core.stats.copy()
        z = Counter()
        result = decision.session(channels, rank, value, selected, z)
        delta = core.stats-before
        m = len(channels[3])
        assert delta["products"] == z["blocks"]
        if z["accepted"]:
            assert z["solves"] == m+1
            assert delta["work"] == z["blocks"]*(33*(m+1)**4+37*(m+1)**2+10)
        else:
            assert not delta
        totals.update(z)
        return result

    with patch.object(raw, "operate", core.operate), patch.object(index, "walk", decision.walk), \
            patch.object(index, "session", session):
        index.assembled()
    print("Named cores", core.stats)


if __name__ == "__main__":
    small()
    sessions()
