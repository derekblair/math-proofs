"""Check the packed field scan, conditional count and serial index arithmetic.

Reuse bit stacks and the program replay from urm-serial-audit. Compare with
integer field sums and literal ordered families of optimal matchings.
"""
from collections import Counter, deque
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path
from random import Random


def load(name):
    spec = spec_from_file_location(name, Path(__file__).with_name(f"urm-{name}-audit.py"))
    mod = module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


serial, pulse = load("serial"), load("pulse")
gate, seq = serial.gate, serial.seq


class IndexTapes(serial.Tapes):
    def tally(self, flags, data):
        """Only the accumulator end test delimits each field."""
        flags, acc = self.fork(flags, lambda last, x: 0)
        while flags:
            a = flags.popleft()
            self.extra += 3
            scratch, carry = deque(), 0
            while acc:
                x, y = acc.popleft(), a & data.popleft()
                p = x ^ y
                scratch.appendleft(p ^ carry)
                carry = (x & y) | (p & carry)
                self.gates += 6
                self.extra += 7
            self.extra += 1
            acc = self.reverse(scratch)
        self.extra += 1
        return acc

    def scalar(self, w, k, cell):
        s = len(w)
        link = self.supply(cell[:1])
        key, coeff = self.supply(cell[1:s+1]), self.supply(cell[s+1:])
        a, b = self.fork(key)
        x, y = self.fork(self.supply(w))
        left, right = self.ge(a, x), self.ge(y, b)
        u = self.tally(self.supply(k), coeff)
        assert not coeff
        take = link.popleft() & left & right
        self.extra += 2
        self.gates += 2
        old, clipped = self.fork(u, lambda last, x: take & x)
        self.gates += len(old)
        self.drop(old)
        return self.deliver(clipped)

    def pair(self, f, w, x, y):
        dst = deque()
        while x:
            dst.appendleft(f(x.popleft(), y.popleft()))
            self.extra += 7
            self.gates += w
        assert not y
        self.extra += 1
        return self.reverse(dst)

    def prepare(self, hot, q, d):
        i, j = self.fork(self.supply(hot))
        u, v = self.fork(self.supply(q))
        l, r = self.fork(self.supply(d))
        x, y = self.fork(u)
        yes = self.pair(lambda a, b: b | a, 1, i, v)
        no, out = self.fork(self.pair(lambda a, b: b & (1 ^ a), 2, j, r))
        trial = self.deliver(y), self.deliver(out), (yes, no, x, l)
        assert self.extra == 124*len(q)+19 and self.gates == 3*len(q)
        return trial

    def decide(self, held, bit, count, word):
        x, y = self.supply(count), self.supply(word)
        if bit is None:
            a, b = self.fork(y)
            delta, bit = self.add(b, x, 1, invert=True)
            word = self.deliver(self.choose(bit, delta, a))
        else:
            word = self.deliver(self.add(x, y, left=bit)[0])
        yes, no, q, d = held
        q = self.deliver(self.choose(bit, yes, q))
        d = self.deliver(self.choose(bit, d, no))
        assert all(not tape for tape in held)
        return word, bit, q, d


def scalar_fee(s, d):
    return 70*s+14*d*d+48*d+24


def checked_scalar(w, k, cell, stats):
    s, d = len(w), len(k)
    t = IndexTapes()
    result = t.scalar(w, k, cell)
    mass = gate.value(cell[s+1:])
    field = (1 << d)-1
    total = sum(a*((mass >> (i*d)) & field) for i, a in enumerate(k))
    live = cell[0] and cell[1:s+1] == w
    assert result == gate.wires(d, (total & field) if live else 0)
    assert t.gates == 12*s+2+6*d*d+d
    assert t.extra == scalar_fee(s, d) <= 13*t.gates
    stats.update(probes=1, tally_wraps=total > field, disabled=not cell[0],
                 score_miss=cell[0] and not live, hits=int(live),
                 scalar_extra=t.extra, scalar_gates=t.gates)
    return result


def changed(s, raw, q, d, stats, tail=()):
    m, h = len(q), len(raw)
    assert h == m*(s+2)
    t = IndexTapes()
    data, need, permit = t.supply(raw), t.supply(q), t.supply(d)
    data.extend(tail)
    out = deque()
    while need:
        out.appendleft(data.popleft() | need.popleft())
        out.appendleft(data.popleft() & permit.popleft())
        t.gates += 2
        t.extra += 13
        for _ in range(s):
            out.appendleft(data.popleft())
            t.extra += 5
        t.extra += 1
    t.extra += 1
    result = list(t.reverse(out))
    assert list(data) == list(tail) and not permit and not out
    expected = raw.copy()
    for i in range(m):
        expected[i*(s+2)] |= q[i]
        expected[i*(s+2)+1] &= d[i]
    assert result == expected
    assert t.gates == 2*m and t.extra == 12*h+8*m+2
    stats.update(banks=1, bank_extra=t.extra-2*h)
    return result


def banks():
    stats = Counter()
    for s, m in product((1, 2, 3), range(3)):
        h = m*(s+2)
        for row in product((0, 1), repeat=h+2*m):
            changed(s, list(row[:h]), row[h:h+m], row[h+m:], stats, (1, 0, 1))
    print("Bank changes with suffix", stats)


def fields():
    rng, stats = Random(580197), Counter()
    for d in (1, 2, 3, 4, 9, 16):
        masks = [gate.wires(d, i) for i in range(1 << d)] if d < 5 else [
            [0]*d, [1]*d, rng.choices((0, 1), k=d)]
        rows = range(1 << (d*d)) if d <= 3 else [
            0, (1 << (d*d))-1, *(rng.getrandbits(d*d) for _ in range(64))]
        for flags, residue in product(masks, rows):
            key = gate.wires(4, rng.randrange(16))
            bits = gate.wires(d*d, residue)
            tail = [0, 1, 1, 0]
            source = deque(bits+tail)
            t = IndexTapes()
            result = t.tally(deque(flags), source)
            assert list(source) == tail and t.extra == 12*d*d+23*d+4 and t.gates == 6*d*d
            cell = [1]+key+bits
            assert list(result) == checked_scalar(key, flags, cell, stats)
            checked_scalar(key, flags, [0]+cell[1:], stats)
            checked_scalar(key, flags, [1, 1 ^ key[0]]+cell[2:], stats)
            stats["suffixes"] += 1
    print("Packed fields", stats)


def walk(q, d, rank, value, probe, stats, *, positions=None):
    m = len(q)
    marker = pulse.Tape(())
    for _ in range(m):
        marker.put(0)
    marker.put(1)
    target = pulse.Tape(())
    if rank:
        for b in reversed(value):
            target.put(b)
    word = gate.wires(m+1, 0 if rank else value)
    before = stats["move_extra"]
    for i in (range(m) if positions is None else positions):
        t = IndexTapes()
        hot = marker.advance(m)
        u, v, held = t.prepare(hot, q, d)
        assert u == q and v == d[:i]+[0]+d[i+1:]
        count = probe(u, v)
        a, b = gate.value(word), gate.value(count)
        word, take, q, d = t.decide(held, target.get() if rank else None, count, word)
        assert take == (value[i] if rank else int(a >= b))
        next_word = a+take*b if rank else a-take*b
        assert gate.value(word) == next_word % (1 << (m+1))
        assert t.extra == (170*m+43 if rank else 200*m+78)
        assert t.gates == 9*m+(6 if rank else 9)*(m+1)
        assert t.extra <= 15*(t.gates-3*m)
        stats.update(decisions=1, move_extra=t.extra, rank_wrap=next_word >= 1 << (m+1))
    for _ in range(2*m+1):
        marker.get()
    assert not marker.bits and not target.bits and target.cost == 4*m*rank
    assert marker.cost + 3*m*m == (11*m+2)*m+6*m+4
    assert stats["move_extra"]-before == m*(170*m+43 if rank else 200*m+78)
    stats.update(walks=1, rank=rank, unrank=not rank)
    return gate.value(word) if rank else tuple(q)


def arbitrary():
    stats, rng = Counter(), Random(581971)
    for m in range(10):
        w = m+1
        for _ in range(120):
            q, d, x = (rng.choices((0, 1), k=m) for _ in range(3))
            seed = rng.getrandbits(w)

            def probe(u, v):
                return (seed+3*gate.value(u)+gate.value(v)) % (1 << w)

            for rank, value in ((True, x), (False, seed)):
                _, old = pulse.indexed(q, d, probe, rank, value)
                assert walk(q, d, rank, value,
                            lambda u, v: gate.wires(w, probe(u, v)), stats) == old
    assert stats["rank_wrap"]
    print("Arbitrary decisions", stats)


def routed():
    totals = Counter()
    for edges, bags in (([], [()]), ([(0, 1)], [(0, 1)]),
                        ([(0, 1), (2, 3)], [(), (0, 1), (2, 3)]),
                        ([(0, 1), (0, 2), (1, 2)], [range(3)])):
        m, s = len(edges), 5
        n = max((v for bag in bags for v in bag), default=-1)+1
        tree = seq.radix.normalize(n, edges, bags, [None]+[0]*(len(bags)-1))
        width = max(1, max(len(node.bag) for node in tree))
        writer = seq.assembly.Writer(edges, s, Counter())
        writer.compile(tree, seq.radix.fiber.schedule(tree, width), width)
        r, tape = len(writer.events), list(writer.tape)
        family = sorted(tuple(int(e in x) for e in edges)
                        for x in seq.radix.slots.core.matchings(edges)
                        if seq.radix.slots.core.unique_matching(edges, x))
        cases = [([0]*m, False), ([3, -4, 3][:m], False)]
        if m == 1:
            cases.append(([-2], True))
        for weights, required in cases:
            words = [gate.wires(s, (1 << (s-1))+w) for w in weights]
            scores = {x: sum(b*w for b, w in zip(x, weights, strict=True)) for x in family
                      if not required or x[0]}
            top = max(scores.values())
            opts = [x for x in scores if scores[x] == top]

            def session(rank, value, size, chosen):
                z = Counter()

                bank = [bit for i in range(m) for bit in
                        (int(required and i == 0), 1, *words[i])]
                q, d = [0]*m, [1]*m
                y = serial.evaluate(m, s, r, tape, bank, z)
                w = y[1:1+s]
                assert y[0] and gate.value(w) == top+(1 << (s-1))
                k = [int(size is None or i == size) for i in range(m+1)]

                def probe(u, v):
                    conditioned = changed(s, bank, u, v, z)
                    result = serial.evaluate(m, s, r, tape, conditioned, z)
                    bits = checked_scalar(w, k, result, z)
                    assert gate.value(bits) == sum(
                        all(l <= b <= h for l, b, h in zip(u, x, v, strict=True))
                        for x in chosen)
                    return bits

                result = walk(q, d, rank, value, probe, z)
                assert z["solves"] == m+1 and z["probes"] == m
                extra = z["arithmetic_extra"]+z["scalar_extra"]+z["move_extra"]
                move = 170*m+43 if rank else 200*m+78
                assert extra == (m+1)*r*serial.fee(s, (m+1)**2)+m*(scalar_fee(s, m+1)+move)
                old_gates = z["gates"]+z["scalar_gates"]+m*(2*m+6*m+(6 if rank else 9)*(m+1))
                assert extra <= 15*old_gates
                assert z["banks"] == m and z["bank_extra"] == m*(10*len(bank)+8*m+2)
                z.update(serial_extra=extra+z["bank_extra"], walk_gates=old_gates)
                totals.update(z)
                return result

            for size in [None, *range(m+1)]:
                chosen = [x for x in opts if size is None or sum(x) == size]
                for i, x in enumerate(chosen):
                    assert session(False, i, size, chosen) == x
                    assert session(True, x, size, chosen) == i
                    totals["round_trips"] += 1
        totals["trees"] += 1
    assert totals["disabled"] and totals["score_miss"] and not totals["rank_wrap"]
    print("Complete serial walks", totals)


if __name__ == "__main__":
    banks()
    fields()
    arbitrary()
    routed()
