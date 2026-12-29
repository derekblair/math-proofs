"""Test addressed key rows, then use them for every signed collision leaf.

Run with python3 -B. Save and reload the absolute cursors in a second
slice before each poll. The oracle reads the original rows.
"""
from collections import Counter
from itertools import product
from random import Random
from unittest.mock import patch

import check_cut_panel_words as panels
import check_cut_stream as stream
from check_bias_readback import adc
from check_cut_pivot import depth, scan as field_scan


class Bank:
    def __init__(self, n, size, rng, slack=0):
        self.n = n
        self.w = n.bit_length()
        self.width = size.bit_length() + slack
        self.bits = [rng.randrange(2) for _ in range(size)]
        self.stamp = self.w*(self.width+2) + self.w*self.width + self.width
        self.read = self.stamp + self.w
        self.limit = self.stamp + depth(n) + self.read
        self.cost = 0
        self.scratch = None

    def cursor_bank(self, count):
        # Use the full address width, allocating just the touched prefix
        # on the synthetic large hosts. The signed test uses the full bank.
        slots = max(count, self.n)
        required = slots*(self.width+1)
        used = (slots if slots <= 1000 else count)*(self.width+1)
        if self.scratch is None:
            self.scratch = Bank(1 << self.width, used, Random(182107+slots),
                                required.bit_length()-used.bit_length())
        assert count*self.scratch.w <= len(self.scratch.bits)
        # A shorter synthetic batch can reuse an oversized scratch address.
        assert self.scratch.width >= required.bit_length()
        return self.scratch

    def transit(self, ptrs):
        pos = 0
        tail = self.bits[len(ptrs)*self.w:]
        for x in ptrs:
            assert 0 <= x < self.n
            pos = self.transfer(pos, x)
        assert pos == len(ptrs)*self.w and tail == self.bits[pos:]
        pos, restored = 0, []
        for _ in ptrs:
            x, pos = self.transfer(pos)
            restored.append(x)
        assert restored == ptrs
        return restored

    def add(self, a, b):
        val, cols = adc(self.width, a, b)
        self.cost += cols
        assert val < 1 << self.width
        return val

    def transfer(self, base, value=None):
        """Advance the bit cursor and the word cursor independently."""
        before = self.cost
        pos, z = base, 0
        for j in range(self.w):
            assert pos < len(self.bits)
            if value is None:
                z |= self.bits[pos] << j
            else:
                self.bits[pos] = (value >> j) & 1
            self.cost += self.width + 2
            pos = self.add(pos, 1)
        nxt = self.add(base, self.w)
        assert pos == nxt and self.cost-before == self.stamp
        if value is None:
            s, cols = adc(self.w, z, (1 << self.w)-1-self.n, 1)
            self.cost += cols
            assert self.cost-before == self.read
            return (z if s < 1 << self.w else None), nxt
        return nxt

    def stage(self, base, rows):
        ptrs = []
        for row in rows:
            ptrs.append(base)
            for x in row:
                base = self.transfer(base, x)
            base = self.transfer(base, self.n)
        return ptrs, base

    def merge(self, ptrs, stats):
        h = depth(self.n)
        buf = self.cursor_bank(len(ptrs))
        buf.cost = 0
        cols = reads = stops = 0
        events = []

        def le(x, y):
            nonlocal cols
            z, c = adc(h, y, (1 << h)-1-x, 1)
            cols += c
            return z >= 1 << h

        for _ in range(self.n):
            ptrs[:] = buf.transit(ptrs)
            cache = [self.transfer(pos) for pos in ptrs]
            reads += len(cache)
            winner = None
            for x, _ in reversed(cache):
                if x is None:
                    stops += 1
                elif winner is None or le(x, winner):
                    winner = x
            if winner is None:
                stats['empty_polls'] += 1
                break
            hits = []
            for i, (x, nxt) in enumerate(cache):
                if x is not None and le(x, winner):
                    hits.append(i)
                    ptrs[i] = nxt
            assert hits
            events.append((winner, hits))
        assert reads == len(ptrs)*min(self.n, len(events)+1)
        assert buf.cost == reads*(buf.stamp+buf.read)
        stats.update(pointer_traffic=buf.cost, reads=reads, stops=stops, id_columns=cols, packets=len(events))
        return events, reads, cols

    def check(self, base, rows, stats):
        old = self.bits.copy()
        self.cost = 0
        offsets, end = self.stage(base, rows)
        cells = sum(len(row)+1 for row in rows)
        assert end == base + cells*self.w
        assert self.bits[:base] == old[:base] and self.bits[end:] == old[end:]
        assert self.cost == cells*self.stamp
        staged = self.bits.copy()
        expected_ends = [pos+len(row)*self.w for row, pos in zip(rows, offsets, strict=True)]
        events, reads, cols = self.merge(offsets, stats)
        assert offsets == expected_ends and self.bits == staged
        expected = [(j, [i for i, row in enumerate(rows) if j in row])
                    for j in sorted(set().union(*rows))]
        assert events == expected
        d, m = len(rows), len(expected)
        _, fee = field_scan(rows, 2, Counter())
        # This lower part of the fee is independent of successful pivots.
        assert max(cells, reads) <= d*(m+1) <= d*d+2*d*m <= fee
        assert cols <= 2*d*m*depth(self.n)
        assert self.cost == cells*self.stamp + reads*self.read
        buf = self.scratch
        spent = self.cost+cols+buf.cost
        reserve = (d*d+2*d*m)*(self.limit+buf.stamp+buf.read)
        assert spent <= reserve
        stats.update(batches=1, cells=cells, traffic=self.cost, exact_end=end == len(old),
                     spent=spent, reserve=reserve,
                     empty_rows=sum(not row for row in rows))
        return events


def census():
    stats, rng = Counter(), Random(182104)
    for d, n in product(range(4), range(5)):
        for mask in range(1 << (d*n)):
            rows = [[j for j in range(n) if mask >> (i*n+j) & 1] for i in range(d)]
            base = mask % 7
            end = base + (mask.bit_count()+d)*n.bit_length()
            bank = Bank(n, end + mask % 2, rng, mask % 3)
            bank.check(base, rows, stats)
    for b in (3, 4, 8, 16, 31):
        for n in (2**b-1, 2**b, 2**b+1):
            rows = [[]] + [sorted({0, n-1, rng.randrange(n), rng.randrange(n)}) for _ in range(9)]
            bank = Bank(n, 9 + sum(len(row)+1 for row in rows)*n.bit_length(), rng)
            bank.check(9, rows, stats)
            bank.check(9, rows[::2], stats)
    assert stats['empty_polls'] and stats['stops'] and stats['exact_end']
    print('Addressed row census', dict(stats), flush=True)


def signed():
    stats, rng = Counter(), Random(182105)
    original = panels.route
    banks = []

    def route(raw, order, counts):
        n, e = len(order), sum(map(len, raw))
        banks.append(Bank(n, (n+e)*n.bit_length(), rng))
        return original(raw, order, counts)

    def checked(n, rows, counts):
        bank, before = banks[0], stats['id_columns']
        assert bank.n == n
        events = bank.check(0, rows, stats)
        counts['id_columns'] += stats['id_columns']-before
        return iter(events)

    with patch.object(panels, 'route', route), patch.object(stream, 'checked', checked):
        panels.main()
    assert len(banks) == 1 and stats['batches'] and stats['packets']
    bank = banks[0]
    print('Reused signed banks', dict(stats, bits=len(bank.bits), width=bank.width,
                                      scratch=len(bank.scratch.bits), address=bank.scratch.width))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    census()
    signed()
