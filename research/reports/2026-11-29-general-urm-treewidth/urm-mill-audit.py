"""Replay the six-head product and the arithmetic of both cell outputs.

The product is checked against integers. Compare each complete core with
the earlier serial implementation before the enclosing interpreter checks
the records. Counters and expected dimensions belong only to the harness.
"""
from collections import Counter, deque
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path
from unittest.mock import patch

spec = spec_from_file_location("decision", Path(__file__).with_name("urm-decision-audit.py"))
decision = module_from_spec(spec)
spec.loader.exec_module(decision)
files, index, raw = decision.files, decision.index, decision.raw
gate, cells, ports, Head = decision.gate, decision.cells, decision.ports, raw.Head


BASE, SRC, DIGITS, ACC, SAVED, OUT = range(6)


def program():
    """Construct all dispatch roots and expand each pop into three cases.

    Gates have concrete operands at this point. Store each command once
    per occurrence, including exits and unused exhaustion branches.
    """
    table, roots = [], {}

    def emit(*fields):
        table.append(fields)
        return len(table)-1

    def leave(phase):
        return emit("dispatch", phase)

    def pop(port, k):
        return emit("pop", port, (k(0), k(1), k(None)))

    def push(port, bit, tail):
        return emit("push", port, bit, tail)

    def column(b, h, l, x, z):
        logic = []

        def full(u, v, c):
            p = u ^ v
            logic.extend((("xor", u, v, p), ("xor", p, c, p ^ c),
                          ("and", u, v, u & v), ("and", p, c, p & c),
                          ("or", u & v, p & c, (u & v) | (p & c))))
            return p ^ c, (u & v) | (p & c)

        a, hi = full(z, z, h)
        logic.append(("and", b, x, b & x))
        t, lo = full(a, b & x, l)
        command = push(SAVED, x, push(OUT, t, leave((b, hi, lo))))
        for item in reversed(logic):
            command = emit(*item, command)
        return command

    roots["load"] = pop(SRC, lambda b: leave("seed") if b is None else
                        push(DIGITS, b, leave("load")))
    roots["seed"] = pop(BASE, lambda x: leave("back") if x is None else
                        push(SAVED, x, push(OUT, 0, leave("seed"))))
    roots["back"] = pop(SAVED, lambda x: leave("pick") if x is None else
                        pop(OUT, lambda z: push(BASE, x, push(ACC, z or 0, leave("back")))))
    roots["pick"] = pop(DIGITS, lambda b: leave("clear") if b is None else leave((b, 0, 0)))
    roots["clear"] = pop(BASE, lambda x: leave("halt" if x is None else "clear"))
    roots["halt"] = leave("halt")
    for b, h, l in product((0, 1), repeat=3):
        roots[b, h, l] = pop(BASE, lambda x: leave("back") if x is None else
                             pop(ACC, lambda z: column(b, h, l, x, z or 0)))
    assert len(roots) == 14 and len(table) == 749
    assert all(row[1] in roots for row in table if row[0] == "dispatch")
    return roots, table


ROOTS, TABLE = program()


class Mill:
    def __init__(self):
        self.acc, self.digits, self.saved, self.out = (Head() for _ in range(4))
        for i, h in enumerate((self.acc, self.digits, self.saved, self.out)):
            h.free.extend([i % 2]*(i+1))

    def times(self, x, y, stats, *, prefixes=False):
        assert not any(h.live for h in (self.acc, self.digits, self.saved, self.out))
        heads = x, y, self.digits, self.acc, self.saved, self.out
        initial = cells(*heads)
        d, r = len(x.live), len(y.live)
        a, b = gate.value(x.live), gate.value(y.live)
        work = steps = atoms = gates = 0
        limit = 2*d*r+3*d+4*r+5
        row = ("dispatch", "load")
        while row != ("dispatch", "halt"):
            op = row[0]
            atoms += 1
            if op == "dispatch":
                steps += 1
                assert steps <= limit
                work += 1
                row = TABLE[ROOTS[row[1]]]
            elif op == "pop":
                bit = heads[row[1]].get()
                if row[1] in (ACC, OUT):
                    assert bit is not None
                work += 1 if bit is None else 3
                row = TABLE[row[2][2 if bit is None else bit]]
            elif op == "push":
                heads[row[1]].put(row[2])
                work += 2
                row = TABLE[row[3]]
            else:
                _, u, v, expected, nxt = row
                assert op in ("xor", "and", "or")
                assert expected == (u ^ v if op == "xor" else u & v if op == "and" else u | v)
                gates += 1
                work += 1
                row = TABLE[nxt]
            if prefixes:
                assert cells(*heads) <= initial+3*d+r
        assert gates == 11*d*r
        assert not any(h.live for h in (x, y, self.digits, self.saved, self.out))
        assert list(self.acc.live) == list(gate.wires(d, (a*b) % (1 << d)))
        assert steps == limit and atoms == 21*d*r+11*d+9*r+10
        assert work == 33*d*r+23*d+14*r+10
        if d == r and d:
            assert work <= 60*d*r+21*d+18*r+6
        assert cells(*heads) <= initial+3*d+r
        stats.update(products=1, unequal=d != r, zero_width=min(d, r) == 0,
                     overflow=a*b >= 1 << d, dispatches=steps, gates=gates,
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
    print("Dispatch roots and command occurrences", len(ROOTS), len(TABLE))
    small()
    sessions()
