"""Run python3 -B. Finish a physical playback without collecting an adjoint list.

The eight-span plan and the prime list are supplied. The register span
holds the current adjoints and the last span starts zeroed. Only the
check code sees both old and new arrays. The last pass packs the signed
answers into the same span in increasing index order. No output copy.
"""
from collections import Counter
from functools import lru_cache
from itertools import permutations
from math import prod
from random import Random
from unittest.mock import patch

import check_cut_bank_reserve as reserve
import check_cut_word_pivot as arithmetic
from check_bias_readback import adc, flatten, invert, locate, seek
from check_cut_bank_translate import Slab, play
from check_cut_odd import screen
from check_cut_word_pivot import Words


def reduce_word(w, x, k):
    assert 0 <= x < 1 << k
    v = 0
    for j in reversed(range(k)):
        v = w.plus(w.plus(v, v), (x >> j) & 1)
    return v


def multiply(w, x, k, y, digits):
    assert 0 <= x < 1 << k and 0 <= y < 1 << digits
    v = 0
    for j in reversed(range(digits)):
        v = w.ripple(k, v, v)
        v = w.ripple(k, v, x if (y >> j) & 1 else 0)
    assert v == x*y < 1 << k
    return v


class Finish:
    """Keep one shared modulus. Read and discharge a site before moving on."""

    def __init__(self, slab, n, p, b, wide, radius):
        self.slab = slab
        self.n, self.p, self.b = n, p, b
        self.s, self.k, self.B = n*(2+p), wide, radius
        self.out = radius.bit_length()+1
        self.stats = Counter()
        self.modulus, self.closed = 1, False
        assert self.out <= wide and len(slab.spans) == 8
        for j, stride in ((5, b), (7, wide)):
            lo, hi = slab.spans[j]
            assert self.s*stride <= hi-lo

    def word(self, i, width, value=None):
        # The block offset is a separate local seek, even on the compact view.
        lo, hi = self.slab.spans[7]
        a = (hi-lo).bit_length()
        j, cost = seek(0, i, width, self.s.bit_length(), a)
        assert j == i*width and cost == (2*self.s.bit_length()+1)*a
        self.stats.update(seek=cost)
        return self.slab.word(7, j//width, width, value)

    def rate(self, bank, width):
        return (bank+1)*6+(2*self.slab.a+1)*(width+1)

    def step(self, q, weight):
        """weight(i) supplies the signed input, whose conversion is external."""
        assert not self.closed
        b, k, s, m, slab = self.b, self.k, self.s, self.modulus, self.slab
        before = slab.stats['access']
        w = Words(q, b)
        shift = reduce_word(w, self.B, k)
        inv = w.reciprocal(reduce_word(w, m, k))
        new = multiply(w, m, k, q, b+1)
        common = 8*(b+1)*k+2*b*w.mul+2*k*(b+1)
        assert w.columns == common
        for i in range(s):
            key, fee = locate(i, self.n, self.p)
            addr, cost = flatten(key, self.n, self.p)
            self.stats.update(locate=fee, flatten=cost)
            x = self.word(i, k)
            assert x < m and addr == i
            g = slab.word(5, addr, b)
            assert g < q
            y = w.times(weight(addr) % q, g)
            neg = w.times(reduce_word(w, x, k), q-1)
            digit = w.times(w.plus(w.plus(y, shift), neg), inv)
            updated = w.ripple(k, x, multiply(w, m, k, digit, b))
            assert updated < new and updated % q == (y+self.B) % q and updated % m == x
            self.word(i, k, updated)
        local = 4*(b+1)*k + 2*w.add + 2*w.mul + 2*k*b + k
        assert w.columns == common+s*(w.mul+local)
        slab.audit({7: (s, s), 5: (s, 0)}, {7: k, 5: b})
        price = s*(self.rate(5, b)+2*self.rate(7, k))
        assert slab.stats['access']-before == price
        self.modulus = new
        self.stats.update(rounds=1, updates=s, columns=w.columns, access=price)

    def compact(self):
        assert not self.closed and self.modulus > 2*self.B
        w, k, slab = self.out, self.k, self.slab
        before = slab.stats['access']
        mask, cells = invert(self.B)
        for i in range(self.s):
            # These two fields can overlap. Read *before* replacing.
            x = self.word(i, k)
            slab.audit({7: (1, 0)}, {7: k})
            assert x <= 2*self.B and (i+1)*w <= (i+1)*k
            y, fee = adc(w, x, mask, 1)
            self.word(i, w, y)
            slab.audit({7: (0, 1)}, {7: w})
            cells += fee
            self.stats.update(overlaps=(i*k < (i+1)*w))
        assert cells == w-1+self.s*w
        price = self.s*(self.rate(7, k)+self.rate(7, w))
        assert slab.stats['access']-before == price
        self.closed = True
        self.stats.update(packed=self.s, saved=self.s*(k-w), columns=cells, access=price)

    def read(self, role, vertex):
        assert self.closed and 0 <= role < self.p+2 and 0 <= vertex < self.n
        key = ('end', role) if role < 2 else ('middle', role-2)
        i, fee = flatten((key, vertex), self.n, self.p)
        before = self.slab.stats['access']
        x = self.word(i, self.out)
        self.slab.audit({7: (1, 0)}, {7: self.out})
        price = self.rate(7, self.out)
        assert self.slab.stats['access']-before == price
        self.stats.update(reads=1, access=price, flatten=fee)
        return x-(1 << (self.out-1))


def exercise(rng, qs, b, k, radius, values, n, p, stats, playback=False):
    s = n*(2+p)
    # A register-only test uses synthetic vectors. The joined test uses
    # an actual product circuit and signed inputs at every prime.
    assert len(values) == s and all(abs(v) <= radius for v in values)
    code = [('mul', s, 0, 1)]
    for i in range(2, s):
        code.append(('mul', s, s, i))
    a = s.bit_length()
    sizes = [0, 1, 0, 3, s*(3+3*a), (s+1)*b, s*(2+3*a+2*b), s*k]
    slab = Slab(sizes, rng.randrange(5), rng.randrange(7), rng, Counter())
    f = Finish(slab, n, p, b, k, radius)
    lo, hi = slab.spans[7]
    saved = bytes(slab.data[hi:])
    for q in qs:
        if playback:
            args = [-1, 2, 3, 4, 1, 2, 1, -1, -1, 1]
            assert values == [prod(args)]*s
            total, adj = play(slab, code, b, q, [x % q for x in args]+[0], s, [])
            assert total == prod(args) % q and not adj
        else:
            args = [1]*s
            for i, x in enumerate(values):
                slab.word(5, i, b, x % q)
            slab.audit({5: (0, s)}, {5: b})
        f.step(q, args.__getitem__)
        assert [slab.word(7, i, k) for i in range(s)] == [(v+radius) % f.modulus for v in values]
        slab.audit({7: (s, 0)}, {7: k})
    unused = bytes(slab.data[lo+s*f.out:])
    guard = bytes(slab.data[:lo])
    f.compact()
    order = list(range(s))
    rng.shuffle(order)
    for i in order:
        assert f.read(*divmod(i, n)) == values[i]
    assert bytes(slab.data[:lo]) == guard and bytes(slab.data[lo+s*f.out:]) == unused
    assert bytes(slab.data[hi:]) == saved
    assert f.stats['seek'] == (2*s*len(qs)+3*s)*(2*s.bit_length()+1)*(s*k).bit_length()
    stats.update(f.stats)
    stats.update(cases=1, empty=not s, equal=(f.out == k), playback=playback)


def check():
    rng = Random(182574)
    stats = Counter()
    # Every subset, all orders, maximum symmetric radius and minimum width.
    # The empty product and the even prime exercise both width boundaries.
    for j in range(5):
        for qs in permutations((2, 3, 5, 7), j):
            m = prod(qs)
            radius = (m-1)//2
            vals = list(range(-radius, radius+1))
            if len(vals) % 2:
                vals.append(0)
            b = max(1, (max(qs, default=1)-1).bit_length())
            exercise(rng, qs, b, m.bit_length(), radius, vals, len(vals)//2, 0, stats)
    for h in (0, 1, 2, 7, 8, 9, 15, 16, 17, 31, 32, 33):
        radius = (1 << h)-1
        qs, b, _ = screen((2*radius).bit_length())
        k = b*len(qs)+1
        rng.shuffle(qs)
        for n in (0, 1, 4):
            values = [rng.randint(-radius, radius) for _ in range(5*n)]
            if n:
                values[:3] = [-radius, 0, radius]
            exercise(rng, qs, b, k, radius, values, n, 3, stats)
    assert stats['equal'] and stats['empty'] and stats['overlaps'] and stats['saved']
    print('intervals', dict(stats), flush=True)
    qs, b, _ = screen((2*48).bit_length())
    stats = Counter()
    exercise(rng, qs[::-1], b, b*len(qs)+1, 48, [-48]*10, 2, 3, stats, playback=True)
    print('joined', dict(stats), flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    # Caching the pure adder preserves the full column charge of each call.
    ripple = lru_cache(maxsize=262144)(adc)
    with patch.object(reserve, 'adc', ripple), patch.object(arithmetic, 'adc', ripple):
        check()
