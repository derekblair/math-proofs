"""Bounded checks of online growth inside one bit bank, with or without pushes."""
from collections import Counter
from itertools import product

from check_flat import Flat, dirty, need, reserve
from check_online_bank import check_image, check_reads
from check_pages import width
from check_relocate import check_page
from check_supply import pack_graph


def span(m, c):
    return m*c.bit_length()+c


class InPlace(Flat):
    """The editor, payload shift and directory rewrite share one mutable array."""
    def __init__(self, ram, extend, port=None):
        self.ram, self.extend = ram, extend
        self.port, self.columns = port, 0
        if port is not None:
            assert not extend and len(ram)+1 == 1 << port
        self.k = self.m = self.c = self.d = self.base = self.end = 0
        self.reads = self.writes = self.pushes = 0

    def prepare(self, width):
        gap = 0
        while gap < self.m and self.length(gap):
            gap += 1
        used = sum(self.length(i) for i in range(self.m))
        s, d = max(self.m, gap+1), max(self.c, used+width)
        if self.port is not None:
            top, work = reserve(self.port, 0, s, d)
            assert work == (2*s.bit_length()+2)*self.port
            self.columns += work
            if top is None or not width:
                return None
            assert top == span(s, d) <= len(self.ram)
        if (s, d) == (self.m, self.c):
            return gap
        end = span(s, d)
        if not self.extend and end > len(self.ram):
            return None
        while len(self.ram) < end:
            self.ram.append(0)
            self.pushes += 1
        self.end = end
        cell = d.bit_length()
        base = s*cell
        for i in reversed(range(used)):
            self.put(base+i, 1, self.get(self.base+i, 1))
        for j in reversed(range(s)):
            self.put(j*cell, cell, self.length(j) if j < self.m else 0)
        self.m, self.c, self.d, self.base = s, d, cell, base
        return gap


def prepare(pool, live, w, stats):
    m, c, cell, base, end = pool.m, pool.c, pool.d, pool.base, pool.end
    old = bytes(pool.ram)
    before, writes, pushes = pool.probes, pool.writes, pool.pushes
    gap = next(i for i in range(len(live)+1) if i not in live)
    used = sum(v for v, _ in live.values())
    scan = (m+min(gap+1, m))*cell
    got = pool.prepare(w)
    cost = pool.probes-before
    assert scan <= 2*end
    if got is None:
        assert cost == scan and pool.writes == writes and pool.pushes == pushes
        assert pool.ram == old and (pool.m, pool.c, pool.d, pool.base, pool.end) == (
            m, c, cell, base, end)
        check_reads(pool, live, stats)
        return None, cost
    assert got == gap and (pool.m, pool.c) == (max(m, gap+1), max(c, used+w))
    pushed = pool.pushes-pushes
    assert pushed == max(0, pool.end-len(old))
    changed = (pool.m, pool.c) != (m, c)
    move = (2*used+base+pool.base) if changed else 0
    assert cost == scan+move and move <= end+pool.end
    assert pool.writes-writes == (used+pool.base if changed else 0)
    if changed:
        stats['moves'] += 1
        stats['payload_overlap'] += 0 < pool.base-base < used
        stats['directory_overlap'] += cell < pool.d and m > 1
        stats['fixed_base'] += pool.base == base
        stats['slots_only'] += c == pool.c
        check_image(pool, live, old+bytes(pushed))
        check_reads(pool, live, stats)
    else:
        assert pool.ram == old
        stats['reuse'] += 1
    return got, cost


def history(ops, size, extend, stats):
    ram = dirty(size.bit_length())[:size]
    pool = InPlace(ram, extend)
    live, probes = {}, 0
    stats['runs'] += 1
    for step, op in enumerate(ops, 1):
        m, c = need(ops[:step])
        z = span(m, c)
        if isinstance(op, tuple):
            w, x = op
            assert 0 < w and 0 <= x < 1 << w
            gap, price = prepare(pool, live, w, stats)
            if gap is None:
                assert not extend and size < z <= span(*need(ops))
                stats['refusals'] += 1
                return None
            probes += price
        old, before = bytes(ram), pool.probes
        if isinstance(op, tuple):
            assert pool.insert(w, x) == gap
            tail = sum(v for i, (v, _) in live.items() if i > gap)
            expected = (m+2*(gap+1))*pool.d + 2*tail+w
            live[gap] = op
        else:
            w, _ = live.pop(op, (0, 0))
            assert pool.drop(op) == bool(w)
            expected = (op < m)*pool.d
            if w:
                tail = sum(v for i, (v, _) in live.items() if i > op)
                expected += (op+m+1)*pool.d + 2*tail
        limit = 3*m*c.bit_length()+2*c
        assert pool.probes-before == expected <= limit
        probes += expected
        assert (pool.m, pool.c, pool.end) == (m, c, z)
        assert pool.ram is ram and len(ram) == max(size, z) == size+pool.pushes
        assert pool.pushes+probes <= max(0, z-size)+step*(4*z+limit)
        check_image(pool, live, old)
        check_reads(pool, live, stats)
        stats['prefixes'] += 1
    stats.update(completed=1, probes=probes, pushes=pool.pushes)
    return pool, probes+pool.pushes


def trials(ops, stats):
    z = span(*need(ops))
    for size in sorted({0, z//2}):
        assert history(ops, size, True, stats) is not None
    for size in sorted({max(z-1, 0), z, z+5}):
        result = history(ops, size, False, stats)
        assert (result is not None) == (size >= z)
    stats['histories'] += 1


def circuit_trials():
    """Exercise the actual adders even on a hit or an overflowing end."""
    stats = Counter()
    cases = ((1, 1), (3, 7), (6, 34), (64, 0), 0, 1, 1 << 65)
    for ops in product(cases, repeat=4):
        final = span(*need(ops))
        for a in range(9):
            initial = dirty(a)
            pool = InPlace(initial[:], False, a)
            for step, op in enumerate(ops, 1):
                m, c = need(ops[:step])
                z = span(m, c)
                before = pool.probes
                if isinstance(op, tuple):
                    w, value = op
                    old, writes = bytes(pool.ram), pool.writes
                    gap = pool.prepare(w)
                    assert (gap is None) == (z >= 1 << a)
                    if gap is None:
                        assert pool.ram == old and pool.writes == writes
                        assert pool.probes-before <= 2*len(initial)
                        stats['refusals'] += 1
                        break
                    assert pool.insert(w, value) == gap
                else:
                    pool.drop(op)
                assert (pool.m, pool.c) == (m, c)
                assert pool.probes-before <= 4*z+3*m*c.bit_length()+2*c
                assert pool.ram[z:] == initial[z:]
            else:
                assert final.bit_length() <= a
                stats['accepted'] += 1
            h = len(ops)
            assert (final.bit_length() <= a) == (pool.end == final)
            assert pool.columns <= h*(2*h.bit_length()+2)*a
            assert not pool.pushes and pool.probes <= 7*h*len(initial)
            stats.update(runs=1, columns=pool.columns, probes=pool.probes,
                         traffic=(a+2)*pool.probes+pool.columns)
    assert stats['accepted']+stats['refusals'] == stats['runs']
    return stats


def signed_history():
    """Decode a suspended graph after growth and handle reuse. Enumerate its jobs."""
    stats = Counter()
    for n, p, sparse in product(range(7), range(5), (False, True)):
        rows = [[j for j in reversed(range(n)) if j != i and
                 (not sparse or (2*i+j) % 3)]*2 for i in range(n)]
        w, word = width(n), pack_graph(rows, p)
        ops = [(w, word), (3, 5), (4, 12), 1, (6, 55), 2, 2**64+1, (w+7, 1 << w)]
        pool, charge = history(ops, 0, True, stats)
        before = pool.probes
        saved = pool.read(0, w)
        assert saved == word and pool.drop(0)
        finish = pool.probes-before
        z, limit = pool.end, 3*pool.base+2*pool.c
        assert finish <= 2*limit and charge+finish <= z+len(ops)*(4*z+limit)+2*limit
        assert pool.read(0, w) is None and pool.read(1, 6) == 55
        assert pool.read(2, w+7) == 1 << w
        check_page(n, rows, p, saved, stats)
        stats['calls'] += 1
    return stats


def main():
    stats = Counter()
    trials([], stats)
    for ops in product(((1, 0), (1, 1), (2, 3), (5, 21), 0, 1, 4), repeat=4):
        trials(ops, stats)
    for w in (7, 8, 15, 16, 31, 32):
        trials([(w, (1 << w)-1), (1, 1), 0, (w-1, 0), (1, 0), 1,
                (w+1, 1 << w), 2, (2, 3), 0, 1, 2, 2**64+1, (2*w+3, 7)], stats)
    for case in ('payload_overlap', 'directory_overlap', 'fixed_base', 'slots_only', 'reuse'):
        assert stats[case]
    print('single bank', dict(stats))
    print('carry guard', dict(circuit_trials()))
    pool, charge = history([(2, 1), (5, 21), 0, (4, 12)], 0, True, Counter())
    print('example (m, c, pushes, probes, charge)',
          (pool.m, pool.c, pool.pushes, charge-pool.pushes, charge))
    print('signed histories', dict(signed_history()))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    main()
