"""Replay individual paired actions and consume packed fields on the same heads.

Use integers for independent short-word and filter answers. Named replays share
the program producer, stepped selector and enumeration oracle. Replace both
whole-cell switches, the pairs inside the core and decision walk, and the
filter at each probe. The pair and filter meters overlap other charges.
"""
from collections import Counter, deque
from functools import partial
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path
from unittest.mock import patch


spec = spec_from_file_location("mill", Path(__file__).with_name("urm-mill-audit.py"))
mill = module_from_spec(spec)
spec.loader.exec_module(mill)
decision, raw, index = mill.decision, mill.raw, mill.index
gate, cells, Head, ports = mill.gate, mill.cells, mill.Head, mill.ports
serial_filter = index.filter_core
GATES = {**decision.GATES, "add": 5, "joint": 7}
MODES = [(op, a, b) for op in GATES
         for a in range(2 if op in ("mux", "accumulate", "joint") else 1)
         for b in range(2 if op == "joint" else 1)]


def program():
    """Keep three right-pop responses, including both ways of reading zero."""
    roots, code = {}, []

    def emit(op, *args):
        code.append((op, *args))
        return len(code)-1

    def column(mode, x, c, y):
        op, a, b = mode
        start = len(code)

        def binary(name, u, v):
            z = u ^ v if name == "xor" else u & v if name == "and" else u | v
            emit(name, u, v, z)
            return z

        if op == "set":
            z = binary("or", y, x)
        elif op == "clear":
            z = binary("and", y, binary("xor", x, 1))
        elif op == "mux":
            z = binary("xor", y, binary("and", a, binary("xor", x, y)))
        else:
            if op == "subtract":
                y = binary("xor", y, 1)
            if op in ("accumulate", "joint"):
                x = binary("and", a, x)
            if op == "joint":
                y = binary("and", b, y)
            p = binary("xor", x, y)
            z = binary("xor", p, c)
            c = binary("or", binary("and", x, y), binary("and", p, c))
        assert len(code)-start == GATES[op]
        emit("push", z)
        emit("exit", c)
        return start

    for mode, x, c in product(MODES, (0, 1), (0, 1)):
        branches = tuple(column(mode, x, c, y) for y in (0, 1, 0))
        roots[mode, x, c] = emit("pop", branches)
    assert len(roots) == 48 and len(code) == 1056
    return roots, code


ROOTS, TABLE = program()
POINTS = {(name, *bits) for name in ("read", "select", "deliver", "write", "done")
          for bits in product((0, 1), repeat=2 if name in ("select", "write") else 1)}


def shuttle(mode, left, right, tmp, carry, stats, seen=None, selector=None):
    """In the four-head loop, a finished pair enables one selector pop."""
    assert not tmp.live and left is not right and tmp not in (left, right)
    free, old, word = left.free.copy(), right.free.copy(), list(right.live)
    d, g, initial = len(left.live), GATES[mode[0]], cells(left, right, tmp)
    j = 1 if selector is None else len(selector.live)
    cap = cells(left, right)+max(d, cells(tmp)) if j else initial
    assert cap <= initial+d
    actions = work = 0
    row = ("read", carry)
    pops = price = 0
    if selector is not None:
        assert mode[0] == "joint" and selector not in (left, right, tmp)
        size, before = cells(selector), selector.free.copy()+list(selector.live)
        row = ("done", carry)
    while True:
        op = row[0]
        if seen is not None:
            seen.add(row if row in POINTS else pc)
        if op == "done":
            if selector is None:
                break
            assert len(left.live) == d and not tmp.live
            assert len(right.live) == max(0, len(word)-pops*d)
            bit = selector.get()
            pops += 1
            price += 1 if bit is None else 3
            assert cells(selector) == size
            if bit is None:
                break
            mode, row = ("joint", 1, bit), ("read", 0)
            continue
        actions += 1
        if op == "read":
            x = left.get()
            work += 1 if x is None else 3
            row = ("deliver", row[1]) if x is None else ("select", x, row[1])
        elif op == "select":
            work += 1
            pc = ROOTS[mode, row[1], row[2]]
            row = TABLE[pc]
        elif op == "pop":
            y = right.get()
            work += 1 if y is None else 3
            pc = row[1][2 if y is None else y]
            row = TABLE[pc]
        elif op == "push":
            tmp.put(row[1])
            work += 2
            end, carry = TABLE[pc+1]
            assert end == "exit"
            if seen is not None:
                seen.add(pc+1)
            row = ("read", carry)
        elif op == "deliver":
            z = tmp.get()
            work += 1 if z is None else 3
            row = ("done", row[1]) if z is None else ("write", z, row[1])
        elif op == "write":
            left.put(row[1])
            work += 2
            row = ("deliver", row[2])
        else:
            _, u, v, result = row
            assert op in ("xor", "and", "or")
            assert result == (u ^ v if op == "xor" else u & v if op == "and" else u | v)
            work += 1
            pc += 1
            row = TABLE[pc]
        assert cells(left, right, tmp) <= cap
    assert cells(left, right, tmp) == cap
    assert not tmp.live and len(left.live) == d and left.free == free
    assert list(right.live) == word[d*j:] and right.free == old+word[:d*j]
    assert actions == j*((6+g)*d+2) and work == j*((14+g)*d+2)-2*max(0, d*j-len(word))
    stats.update(passes=j, positions=d*j, pair_actions=actions, pair_work=work, pair_gates=g*d*j)
    if selector is not None:
        assert not selector.live and selector.free == before
        assert pops+actions == j*(13*d+3)+1
        assert price+work == j*(21*d+5)+1-2*max(0, d*j-len(word))
        stats.update(scans=1, scan_actions=pops+actions, scan_work=price+work)
    return row[1], work+price


def short_words():
    stats, scratch, seen = Counter(), decision.head(), set()
    for d, r in product(range(5), repeat=2):
        mask = (1 << d)-1
        for x, y, c in product(range(1 << d), range(1 << r), (0, 1)):
            v, kept = y & mask, c << d
            for op, a, b in MODES:
                expected = {"set": kept+(v | x), "clear": kept+(v & ~x),
                            "mux": kept+(x if a else v), "subtract": x+(mask-v)+c,
                            "accumulate": a*x+v+c, "add": x+v+c, "joint": a*x+b*v+c}[op]
                l = decision.head(gate.wires(d, x))
                h = decision.head(gate.wires(r, y))
                carry, _ = shuttle((op, a, b), l, h, scratch, c, stats, seen)
                assert gate.value(l.live)+(carry << d) == expected
                stats.update(short=d > r, suffix=d < r, empty=not d, carry_out=carry)
    assert seen == POINTS.union(range(len(TABLE))) and len(seen) == 1070
    print("Paired words at independent widths", stats)


def short_scans():
    stats = Counter()
    for j, d, r in product(range(4), repeat=3):
        mask = (1 << d)-1
        for k, x, y in product(range(1 << j), range(1 << d), range(1 << r)):
            selector, acc, data = (decision.head(gate.wires(w, z))
                                   for w, z in ((j, k), (d, x), (r, y)))
            scratch = Head() if k % 2 else decision.head()
            shuttle(("joint", 1, 0), acc, data, scratch, 0, stats, selector=selector)
            value = x+sum((y >> (i*d)) & mask for i in range(j) if (k >> i) & 1)
            assert gate.value(acc.live) == value & mask
            stats.update(padded=r < d*j, trailing=r > d*j, empty=not j)
    print("Four-head scans at independent widths", stats)


class Core(mill.Core):
    def pair(self, op, x, y, a=0, b=0):
        assert len(x.live) == len(y.live)
        mode = ("subtract" if op == "compare" else op, a, b)
        carry, price = shuttle(mode, x, y, self.tmp, int(op == "compare"), self.stats)
        self.work += price
        if op == "compare":
            self.work += ports.drain(x)
            return carry
        return x


class Walk(decision.Controller):
    def pair(self, op, x, y, take=0, carry=None):
        if carry is None:
            carry = int(op == "subtract")
        bit, price = shuttle((op, take, 0), x, y, self.scratch, carry, self.stats)
        self.work += price
        return x, bit


def filter_fee(s, d):
    return 82*s+21*d*d+45*d+25


class Sieve:
    def __init__(self):
        self.stats = Counter()

    def __call__(self, w, k, fields, *, stale=False):
        live, score, mass = fields
        s, d = len(w), len(k)
        assert len(score) == s and len(mass) == d*d
        packed, mask = gate.value(mass), (1 << d)-1
        reference = sum((packed >> (i*d)) & mask for i, a in enumerate(k) if a)
        good = live and score == w
        expected = gate.wires(d, reference if good else 0)
        old = serial_filter(w.copy(), k.copy(), (live, score.copy(), mass.copy()))
        assert list(old) == expected
        flag = Head(deque([live]))
        key, target, selector, data = map(Head, (score, w, k, mass))
        bit, work = ports.pop_zero(flag)
        x, p = ports.fork(key, lambda _, b: b, self.stats, used=True)
        y, q = ports.fork(target, lambda _, b: b, self.stats, used=True)
        tmp = Head()
        left, u = shuttle(("subtract", 0, 0), x, y, tmp, 1, self.stats)
        right, v = shuttle(("subtract", 0, 0), target, key, tmp, 1, self.stats)
        enabled = bit & (left & right)
        assert enabled == good
        work += p+q+u+v+ports.drain(x)+ports.drain(target)+2

        acc, tally = ports.fork(selector, lambda _, b: 0, self.stats, used=True)
        scratch = decision.head() if stale else Head()
        extent = cells(selector, data, acc)+max(d, cells(scratch))
        _, cost = shuttle(("joint", 1, 0), acc, data, scratch, 0, self.stats, selector=selector)
        tally += cost
        assert cells(selector, data, acc, scratch) == extent
        assert not data.live and gate.value(acc.live) == reference & mask
        assert tally == 21*d*d+23*d+4
        result, p = ports.fork(acc, lambda _, b: enabled & b, self.stats, used=True)
        work += tally+p+d+ports.drain(acc)
        assert work == filter_fee(s, d) <= 2*raw.ribbon.index.scalar_fee(s, d)
        assert list(result.live) == expected
        assert not any((w, k, mass, score, acc.live, scratch.live, tmp.live))
        self.stats.update(filters=1, filter_cost=work, fields=d, tally=tally,
                          wraps=reference > mask, absent=not live, unequal=live and not good)
        return result.live


def filters():
    sieve = Sieve()
    for s, d in ((1, 1), (2, 1), (3, 1), (1, 2), (2, 2)):
        for live, w, x, k, y in product((0, 1), range(1 << s), range(1 << s),
                                       range(1 << d), range(1 << (d*d))):
            sieve(deque(gate.wires(s, w)), deque(gate.wires(d, k)),
                  (live, deque(gate.wires(s, x)), deque(gate.wires(d*d, y))), stale=live)
    assert sieve.stats["wraps"] and sieve.stats["absent"] and sieve.stats["unequal"]
    print("Short packed filters", sieve.stats)


def sessions():
    core, sieve = Core(), Sieve()
    selectors, switches = Counter(), Counter()
    files = decision.files
    old_play = files.play
    events = []

    def switch_pair(take, x, y, scratch):
        carry, fee = shuttle(("mux", take, 0), x, y, scratch, 0, switches)
        assert carry == 0
        return fee

    def play(*args, **kwargs):
        before = core.stats["core_work"]
        result = old_play(*args, switch_pair=switch_pair, **kwargs)
        events.append(("solve", core.stats["core_work"]-before))
        return result

    def reply(*args):
        before = sieve.stats["filter_cost"]
        result = sieve(*args)
        events.append(("filter", sieve.stats["filter_cost"]-before))
        return result

    def session(channels, rank, value, selected, totals):
        z = Counter()
        events.clear()
        previous = switches.copy()
        first, second = core.stats.copy(), sieve.stats.copy()
        result = decision.session(channels, rank, value, selected, z)
        play, probe = core.stats-first, sieve.stats-second
        m = len(channels[3])
        s, d = len(channels[0])+max(1, m.bit_length())+1, m+1
        assert z["blocks"] == play["products"] and z["probes"] == probe["filters"]
        cells_paid = switches-previous
        assert cells_paid["passes"] == z["cell_switches"] == 2*z["blocks"]
        assert cells_paid["pair_work"] == z["switch_work"]
        arithmetic = play["core_work"]+probe["filter_cost"]
        assert sum(cost for _, cost in events) == arithmetic
        if z["accepted"]:
            assert z["solves"] == m+1 and z["probes"] == m
            r, extra = divmod(z["blocks"], m+1)
            assert not extra and len(channels[1]) == r*r+2*r+(2*r+1)*(1+s+d*d+m)
            assert play["core_work"] == z["blocks"]*(33*d**4+164*d*d+297*s+83)
            assert probe["filter_cost"] == m*filter_fee(s, d)
            solve = ("solve", r*(33*d**4+164*d*d+297*s+83))
            assert events == [solve]+[solve, ("filter", filter_fee(s, d))]*m
            saved = r*(60*d**4+155*d*d+260*s+83)
            scalar = raw.ribbon.index.scalar_fee(s, d)
            assert play["core_work"]+probe["filter_cost"] <= 2*(saved+m*(saved+scalar))
            assert play["passes"] == 10*z["blocks"] and probe["passes"] == (2+d)*m
            assert z["decision_passes"] == (5 if rank else 6)*m
        else:
            assert not (events or play or probe or z["decision_passes"])
        totals.update(z)
        totals.update(arithmetic=arithmetic, charged=z["trace_work"]+arithmetic,
                      paired=z["decision_passes"]+play["passes"]+probe["passes"]+cells_paid["passes"],
                      actions=z["decision_pair_actions"]+play["pair_actions"]+
                      probe["pair_actions"]+cells_paid["pair_actions"])
        return result

    with patch.object(files, "Pack", partial(decision.control.SteppedPack, stats=selectors)), \
            patch.object(files, "play", play), patch.object(raw, "operate", core.operate), \
            patch.object(index, "filter_core", reply), \
            patch.object(decision, "Controller", Walk), patch.object(index, "walk", decision.walk), \
            patch.object(index, "session", session):
        index.assembled()
    print("Pairs in named arithmetic cores", core.stats)
    print("Named probe filters", sieve.stats)
    print("Whole-cell switches", switches)
    print("Selector steps", selectors)


if __name__ == "__main__":
    print("Dispatch roots, command occurrences and fixed points", len(ROOTS), len(TABLE), len(POINTS))
    short_words()
    short_scans()
    filters()
    sessions()
