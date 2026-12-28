"""Replay one moving selector tape against explicit indexed decisions.

A direct oracle edits one mask position and uses integer arithmetic. The
forward walk only consumes the heads of the selector and target tapes.
The generated cases reuse the routed probe and its masked-family checks.
"""
from collections import Counter, deque
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path
from random import Random
from unittest.mock import patch


spec = spec_from_file_location("index", Path(__file__).with_name("urm-routing-index-audit.py"))
index = module_from_spec(spec)
spec.loader.exec_module(index)
gate, family = index.gate, index.fiber


def indexed(q, d, probe, rank, x):
    """Reference decision trace with the original suffix fold for ranking."""
    q, d = list(q), list(d)
    trace, terms = [], []
    for i in range(len(q)):
        no = d.copy()
        no[i] = 0
        count = probe(q, no)
        take = x[i] if rank else int(x >= count)
        if rank:
            terms.append(take*count)
        elif take:
            x -= count
        if take:
            q[i] = 1
        else:
            d[i] = 0
        trace.append((tuple(no), count, take, tuple(q), tuple(d)))
    if not rank:
        return trace, tuple(q)
    total = 0
    for n in reversed(terms):
        total = (total+n) % (1 << (len(q)+1))
    return trace, total


class Tape:
    def __init__(self, tail):
        self.bits, self.cost = deque(tail), 0

    def put(self, bit):
        self.bits.appendleft(bit)
        self.cost += 2

    def get(self):
        self.cost += 2
        return self.bits.popleft()

    def advance(self, width):
        reverse, hot = [], []
        for _ in range(width):
            bit = self.get()
            hot.append(bit)
            reverse.append(bit)
            self.cost += 2
        for _ in range(width):
            self.put(reverse.pop())
            self.cost += 2
        self.put(0)
        return hot


def select(g, flag, x, y):
    return tuple(g.xor(b, g.both(flag, g.xor(a, b))) for a, b in zip(x, y, strict=True))


def pulse(q, d, probe, rank, x, stats, oracle=None):
    trace, result = indexed(q, d, oracle or probe, rank, x)
    m, w = len(q), len(q)+1
    pulse_tail, target_tail = (1, 0, 1, 0), (0, 1, 1)
    head, target = Tape(pulse_tail), Tape(target_tail)
    for _ in range(m):
        head.put(0)
    head.put(1)
    if rank:
        for bit in reversed(x):
            target.put(bit)
    word = gate.wires(w, 0 if rank else x)
    patches, old = gate.Gates(), gate.Gates()
    for i in range(m):
        hot = head.advance(m)
        assert head.cost == 2*(m+1)+(i+1)*(8*m+2)
        assert hot == gate.wires(m, 1 << i)
        no = tuple(patches.both(a, patches.xor(b, 1)) for a, b in zip(d, hot, strict=True))
        yes = tuple(patches.either(a, b) for a, b in zip(q, hot, strict=True))
        count = probe(q, no)
        assert 0 <= count < 1 << w
        bits = gate.wires(w, count)
        if rank:
            take = target.get()
            word, carry = old.ripple(old.mask(take, bits), word)
            stats["wraps"] += carry
        else:
            stats["equal"] += gate.value(word) == count
            diff, take = old.ripple(word, [old.xor(b, 1) for b in bits], 1)
            word = select(old, take, diff, word)
        q = select(old, take, yes, q)
        d = select(old, take, d, no)
        assert (no, count, take, q, d) == trace[i]
        stats["zero"] += count == 0
    assert tuple(head.bits) == (0,)*m+(1,)+(0,)*m+pulse_tail
    for _ in range(2*m+1):
        head.get()
    assert tuple(head.bits) == pulse_tail and tuple(target.bits) == target_tail
    assert target.cost == (4*m if rank else 0)
    assert old.count == m*(6*m+(6 if rank else 9)*w) and patches.count == 3*m*m
    charge = head.cost+patches.count+target.cost
    reserve = (11*m+2)*m+10*m+4
    assert charge == reserve-(0 if rank else 4*m)
    actual = gate.value(word) if rank else tuple(q)
    assert actual == result
    stats.update(rank=int(rank), unrank=int(not rank), decisions=m, empty=m == 0,
                 patch_gates=patches.count, charge=charge, reserve=reserve)
    return actual


def arbitrary():
    stats, rng = Counter(), Random(57197)
    for m in (0, 1, 2, 3, 4, 7, 15, 31):
        limit = (1 << (m+1))-1
        probes = (lambda q, d: 0, lambda q, d: 1, lambda q, d: limit,
                  lambda q, d: (17*gate.value(q)+11*gate.value(d)+5) & limit)
        if m <= 3:
            words = list(product((0, 1), repeat=m))
            cases = product(words, words, words, probes)
        else:
            def word():
                return tuple(rng.choices((0, 1), k=m))
            cases = ((word(), word(), word(), p) for _ in range(20) for p in probes)
        for q, d, x, probe in cases:
            pulse(q, d, probe, True, x, stats)
            for top in (0, 1):
                pulse(q, d, probe, False, gate.value(x)+(top << m), stats)
    assert all(stats[k] for k in ("wraps", "zero", "equal", "empty"))
    print("Arbitrary pulse probes", stats)


class TreeIndex(index.Index):
    def navigate(self, q, d, size, *, index=None, target=None):
        assert (target is None) != (index is None)

        def routed(u, v):
            return gate.value(self.probe(u, v, size))

        def literal(u, v):
            return len(family(self.opts, u, v, size))

        return pulse(q, d, routed, target is not None, target if index is None else index,
                     self.stats, literal)


def trees():
    stats = Counter()
    with patch.object(index, "Index", TreeIndex):
        index.check([], [()], stats)
        index.check([(0, 1)], [(0, 1)], stats)
        index.check([(0, 1), (2, 3)], [(), (0, 1), (2, 3)], stats)
        index.check([(0, 1), (0, 2), (1, 2)], [range(3)], stats)
    assert stats["probes"] == stats["fibers"]+stats["decisions"]
    assert stats["rank"] == stats["unrank"] == stats["round trips"]
    assert stats["lower optima"] and stats["absent probes"] and not stats["wraps"]
    print("Routed pulse walks", stats)


def guards():
    stats = Counter()
    for k in range(11):
        for row in product((0, 1), repeat=k):
            for tail in ((), (0, 1), (1, 1, 0, 0)):
                source, g = Tape(row+tail), gate.Gates()
                bad = 0
                for _ in range(k):
                    bad = g.either(bad, source.get())
                assert bad == any(row) and tuple(source.bits) == tail
                assert source.cost == 2*k and g.count == k
                stats.update(cases=1, rejected=bad, gates=g.count, reads=k, moves=k)
    print("Outside guard", stats)

    short = Counter()
    for k in range(1, 11):
        for length in range(k):
            for row in product((0, 1), repeat=length):
                for start in (0, 1):
                    source, g, bad = deque(row), gate.Gates(), start
                    for _ in range(k):
                        bad = g.either(bad, source.popleft() if source else 0)
                    assert not source and bad == (start or any(row)) and g.count == k
                    short.update(cases=1, padded=k-length, gates=g.count)
    print("Short guard", short)


if __name__ == "__main__":
    guards()
    arbitrary()
    trees()
