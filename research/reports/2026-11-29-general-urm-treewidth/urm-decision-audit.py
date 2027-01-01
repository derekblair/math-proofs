"""Run physical mask, marker and index operations in the named walks.

Check short words against integer arithmetic, then keep the same probe,
delivery, two earlier meters and enumeration oracle as the file replay.
The third meter runs only after acceptance. Its head operations and gates
can overlap older charges. The tests make no peak space claim for a walk.
"""
from collections import Counter, deque
from functools import partial
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path
from unittest.mock import patch


spec = spec_from_file_location("control", Path(__file__).with_name("urm-spindle-control-audit.py"))
control = module_from_spec(spec)
spec.loader.exec_module(control)
files = control.files
index, raw, ports = files.index, files.raw, files.ports
gate, cells, turn = index.gate, files.cells, files.turn
GATES = {"set": 1, "clear": 2, "mux": 3, "subtract": 6, "accumulate": 6}


def head(bits=()):
    h = raw.Head(deque(bits))
    h.free.extend((1, 0, 1))
    return h


class Controller:
    def __init__(self):
        self.stats = Counter()
        self.work = 0
        self.scratch = head()

    def fork(self, src, zero=False):
        dst, cost = ports.fork(src, lambda last, x: 0 if zero else x, self.stats, used=True)
        self.work += cost
        return dst

    def pair(self, op, x, y, take=0, carry=None):
        """Read to left exhaustion, padding a short right word with zeros."""
        tmp = self.scratch
        assert not tmp.live and x is not y
        width, left, right = len(x.live), x.free.copy(), y.free.copy()
        original = list(y.live)
        initial = cells(x, y, tmp)
        if carry is None:
            carry = int(op == "subtract")
        fee = 0
        gates = GATES[op]
        while (a := x.get()) is not None:
            b, cost = ports.pop_zero(y)
            if op == "set":
                bit = b | a
            elif op == "clear":
                bit = b & (1 ^ a)
            elif op == "mux":
                bit = b ^ (take & (a ^ b))
            else:
                if op == "subtract":
                    b ^= 1
                else:
                    a &= take
                p = a ^ b
                bit, carry = p ^ carry, (a & b) | (p & carry)
            tmp.put(bit)
            fee += 6+cost+gates
            assert cells(x, y, tmp) <= initial+len(tmp.live)
        fee += 1+turn(tmp, x)
        assert not tmp.live and len(x.live) == width and list(y.live) == original[width:]
        assert x.free == left and y.free == right+original[:width]
        assert cells(x, y, tmp) <= initial+width
        assert fee == (14+gates)*width+2-2*max(0, width-len(original))
        self.stats.update(passes=1, positions=width, pair_work=fee, gates=gates*width)
        self.work += fee
        return x, carry

    def stage(self, hot, force, permit):
        before, m = self.work, len(hot.live)
        copy, q, d = self.fork(hot), self.fork(force), self.fork(permit)
        required = self.fork(force)
        yes, _ = self.pair("set", hot, q)
        no, _ = self.pair("clear", copy, d)
        allowed = self.fork(no)
        assert self.work-before == 5*(18*m+3)+31*m+4
        return required, allowed, (yes, no, force, permit)

    def commit(self, pending, take):
        yes, no, q, d = pending
        before, m = self.work, len(q.live)
        force, _ = self.pair("mux", yes, q, take)
        permit, _ = self.pair("mux", d, no, take)
        assert self.work-before == 2*(17*m+2)
        return force, permit

    def debit(self, word, count):
        before, d = self.work, len(word.live)
        delta, take = self.pair("subtract", self.fork(word), count)
        out, _ = self.pair("mux", delta, word, take)
        assert self.work-before == 18*d+3+20*d+2+17*d+2
        return out, take

    def seed(self, choices, rank, request):
        m = len(choices.live)
        self.work += 1
        if rank:
            word = self.fork(choices, zero=True)
            word.put(0)
            self.work += 2
            assert list(word.live) == [0]*(m+1)
        else:
            word = request
        todo, marker = head(), head()
        while choices.get() is not None:
            todo.put(1)
            marker.put(0)
            self.work += 7
        marker.put(1)
        self.work += 3
        assert self.work == 1+7*m+3+rank*(18*m+5)
        assert todo.live == raw.marks(m) and list(marker.live) == [1]+[0]*m
        return word, todo, marker

    def advance(self, marker, edges):
        m, bits = len(edges), list(marker.live)
        data = raw.Tape()
        data.src = marker.live
        saved, timer, fresh, held, hot = head(), head(), head(), head(), head()
        data.saved = saved.live
        stats = Counter()
        free = timer.free, marker.free, saved.free, fresh.free, held.free, hot.free
        hot.live, renewed = data.field(edges, stats, free=free, prefixes=True)
        fee = stats["field_work"]+turn(saved, marker)+2
        marker.put(0)
        assert list(marker.live) == [0]+bits and renewed == raw.marks(m)
        assert list(hot.live) == (bits+[0]*m)[:m]
        assert fee == 22*m+5-9*max(0, m-len(bits))
        self.work += fee
        self.stats.update(shifts=1, shift_work=fee, short=len(bits) < m)
        return hot, renewed

    def finish(self, marker, permit, unused):
        self.work += 1
        for h in marker, permit, unused:
            expected = 3*len(h.live)+1
            fee = ports.drain(h)
            assert fee == expected and not h.live
            self.work += fee


def passes():
    """Drive all modes and both initial carries on independent word lengths."""
    z, machine = Counter(), Controller()
    for m, n in product(range(5), repeat=2):
        mask = (1 << m)-1
        for a, b, carry in product(range(1 << m), range(1 << n), (0, 1)):
            low = b & mask
            retained = carry << m
            cases = (("set", 0, retained+(a | low)),
                     ("clear", 0, retained+(low & ~a)),
                     ("mux", 0, retained+low),
                     ("mux", 1, retained+a),
                     ("subtract", 0, a+(mask-low)+carry),
                     ("accumulate", 0, low+carry),
                     ("accumulate", 1, a+low+carry))
            for mode, take, expected in cases:
                x, y = head(gate.wires(m, a)), head(gate.wires(n, b))
                out, bit = machine.pair(mode, x, y, take, carry)
                assert gate.value(out.live)+(bit << m) == expected
                z.update(padded=m > n, suffix=m < n, empty=not m, carry_out=bit)
    z.update(machine.stats)
    print("Seven decision modes with independent extents", z)


def small():
    z, machine = Counter(), Controller()
    for m in range(7):
        for width in range(7):
            for bits in product((0, 1), repeat=width):
                machine.advance(head(bits), raw.marks(m))
    for m in range(5):
        for a, q, d, take in product(range(1 << m), range(1 << m), range(1 << m), (0, 1)):
            u, v, pending = machine.stage(*(head(gate.wires(m, x)) for x in (a, q, d)))
            assert gate.value(u.live) == q and gate.value(v.live) == d & ~a
            left, right = machine.commit(pending, take)
            assert gate.value(left.live) == (q | a if take else q)
            assert gate.value(right.live) == (d if take else d & ~a)
            z.update(masks=1, multi=a.bit_count() > 1)
    for d in range(7):
        for x, y in product(range(1 << d), repeat=2):
            a, b = gate.wires(d, x), gate.wires(d, y)
            word, bit = machine.debit(head(a), head(b))
            assert bit == (x >= y) and gate.value(word.live) == x-bit*y
            for take in (0, 1):
                word, carry = machine.pair("accumulate", head(a), head(b), take)
                assert gate.value(word.live)+(carry << d) == take*x+y
                z.update(credits=1, wraps=carry)
            z.update(debits=1, equal=x == y)
    z.update(machine.stats)
    assert z["wraps"] and z["multi"] and z["short"]
    print("Decision head checks with stale cells", z)


def walk(src, choices, q, d, rank, value, selected, totals):
    m = len(q)
    machine, request = Controller(), head(value)
    word, todo, marker = machine.seed(head(choices), rank, request)
    q, d = head(q), head(d)

    def subtotal():
        files_and_bank = totals["file_work"]+totals["fork_replay"]
        files_and_bank += 8*totals["bank_reads"]+totals["replays"]
        ports = totals["port_work"]+totals["target_work"]+totals["filter_work"]
        return files_and_bank+ports+machine.work

    totals["initial"] = subtotal()
    i = 0
    while todo.get() is not None:
        start = subtotal()
        before = machine.work
        machine.work += 3
        hot, src.edges = machine.advance(marker, src.edges)
        assert list(hot.live) == [int(i == j) for j in range(m)]
        required, allowed, pending = machine.stage(hot, q, d)
        expected = sum(index.in_masks(x, required.live, allowed.live) for x in selected)
        count = raw.Head(src.probe(required.live, allowed.live, totals))
        assert gate.value(count.live) == expected and not (required.live or allowed.live)
        if rank:
            take = request.get()
            assert take is not None
            machine.work += 3
            word, _ = machine.pair("accumulate", count, word, take)
        else:
            word, take = machine.debit(word, count)
        q, d = machine.commit(pending, take)
        common = 3+22*m+5+5*(18*m+3)+31*m+4+2*(17*m+2)
        branch = 3+20*(m+1)+2 if rank else 55*(m+1)+7
        assert machine.work-before == common+branch
        increase = subtotal()-start
        assert increase >= common+branch
        totals.update(round_cost=increase, walk_ticks=1)
        i += 1
    assert i == m and src.edges == raw.marks(m)
    assert list(marker.live) == [0]*m+[1]+[0]*m
    if rank:
        assert not request.live
    else:
        assert gate.value(word.live) == 0
    last = subtotal()
    machine.finish(marker, d, q if rank else word)
    assert subtotal()-last == 12*m+7+(0 if rank else 3)
    totals.update(exit_cost=subtotal()-last, walk_ticks=1)
    expected = 197*m*m+93*m+16 if rank else 232*m*m+112*m+14
    assert machine.work == expected <= src.paid
    totals.update(rank=rank, unrank=not rank, decisions=i, decision_work=machine.work)
    totals.update({"decision_"+k: v for k, v in machine.stats.items()})
    return list(word.live if rank else q.live)


def session(channels, rank, value, selected, totals):
    z = Counter()
    result = files.checked_session(channels, rank, value, selected, z)
    work = z["decision_work"]
    assert bool(work) == bool(z["accepted"]) and work <= z["paid"]
    assert z["both"]+work+z["additional"] <= 19*z["paid"]
    # The producer has an external account. Charge a tick each for the
    # build, delivery and check, then one per round and the walk stop.
    ticks = 3+z["walk_ticks"]
    assert ticks == (len(channels[3])+4 if z["accepted"] else 3)
    assert ticks <= work+3
    check = z["setup_work"]+z["marker_work"]+z["disabled_work"]+z["initial"]
    trace = z["delivery"]+check+z["round_cost"]+z["exit_cost"]
    assert trace == z["delivery"]+z["both"]+work
    assert trace+ticks+z["additional"] <= z["delivery"]+20*z["paid"]+3
    totals.update(z)
    totals.update(three=z["both"]+work, trace_work=trace, trace_ticks=ticks, check_cost=check)
    return result


if __name__ == "__main__":
    passes()
    small()
    stats = Counter()
    with patch.object(files, "Pack", partial(control.SteppedPack, stats=stats)), \
            patch.object(index, "walk", walk), patch.object(index, "session", session):
        index.assembled()
    print("Selector steps within the decision traces", stats)
