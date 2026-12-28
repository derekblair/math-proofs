"""Bounded integer checks for the VC estimate and active-role recurrence.

Run with python3 -B. Enumerate row families, including the empty family,
rather than just matrices with a bounded number of rows. Program costs
below use abstract widths and do not execute the Lean writer.
"""
from collections import Counter
from itertools import product
from math import comb

from check_archive import c
from check_levels import directory_price
from check_moment_width import screen
from check_shores import pivots
from check_walk_tail import prices

bits = int.bit_length
bits_set = int.bit_count


def bound(r, v):
    return sum(comb(r, i) for i in range(v+1))


def families():
    stats = Counter()
    for n in range(5):
        # Rows and sets of columns are both represented by masks.
        masks = range(1 << n)
        sets = [frozenset(j for j in range(n) if x >> j & 1) for x in masks]
        for key in range(1 << len(masks)):
            rows = [x for x in masks if key >> x & 1]
            cols = pivots([sets[x] for x in rows], range(n))
            basis = sum(1 << j for j in cols)
            projected = {x & basis for x in rows}
            assert len(rows) == len(projected)
            shattered = {s for s in masks if len({s & x for x in rows}) == 1 << bits_set(s)}
            local = {s for s in masks if len({s & x for x in projected}) == 1 << bits_set(s)}
            assert local == {s for s in shattered if s & basis == s}
            r = len(cols)
            v = max(map(bits_set, shattered), default=0)
            q = bound(r, v)
            assert len(rows) <= len(local) <= q <= min((r+1)**v, 2**r)
            stats.update(families=1, equality=len(rows) == q, strict=q < 2**r,
                         fewer_columns=r < n, shattered=len(shattered))
    return stats


def degree(a):
    return max(0, a*(a+1)//2-1)


def cap(k, q, d, a):
    return 2**d*((1+6*2**k)*(d+1))**a*(2*q+1)**degree(a)


def growth():
    stats = Counter()
    for k, q in product(range(11), (0, 1, 2, 3, 7, 16, 257)):
        # Every terminal singleton is allowed, and every nontrivial
        # cut uses the maximum possible palette at the given width.
        size = [6 if a == 1 else 1 for a in range(k+1)]
        for a, x in enumerate(size):
            assert x <= cap(k, q, 0, a)
        for d in range(10):
            following = [1]
            for a in range(1, k+1):
                x, y = cap(k, q, d, a), cap(k, q, d, a-1)
                assert degree(a) == sum(range(2, a+1))
                fan = (2*q+1)**(a if a > 1 else 0)
                total = 1
                for b in range(a+1):
                    full = b == 0 or b == a
                    choices = 1 if full else (2*q+1)**a
                    cost = 2+choices*(size[b]+size[a-b]+2)
                    assert cost <= (x if full else 0)+6*fan*y
                    total += comb(a, b)*cost
                    stats['branches'] += 1
                upper = 2*x+(1+6*2**k)*fan*y
                assert total <= upper <= cap(k, q, d+1, a)
                following.append(total)
                stats['steps'] += 1
            size = following
    return stats


def charges():
    stats = Counter()
    for n, p, M in product((0, 1, 2, 3, 8, 17, 257, 2**32+1), (0, 1, 3, 5, 8), (1, 7, 2**32+1)):
        h, u, k = bits(n), bits(M), p+2
        B, T, screening = screen(n, M, p, stats)[4:7]
        port = bits(k)+h
        copy = 2*(port+T+2)+3*port+1

        def cost(order, length, digits):
            count, A, D = k*order, port+digits+1, digits+1
            wire, _, run, unit, shared, each, _ = prices(B, T, A, D, u, count)
            frame = D+2+3*A+2*B+1
            init = frame+2*D+1
            setup = 2*(count+length+1)*wire+B+2+length*run+wire+D+2+2*frame
            writer = ((length+1)*init+D+1+(order+1)*screening+T*setup
                      + shared+count*(T*unit+each+copy)+port+1)
            gate = init+T*(2*wire+run)
            vertex = screening+T*2*k*wire+k*(T*unit+each+copy)
            emit = digits+(3+T)*(digits+3+port+3*digits+1)
            return writer, gate, vertex, emit

        for r, v in product((0, 1, 2, 4, 8, 16, 128), (0, 1, 2, 3, 8)):
            q = bound(r, v)
            assert q <= min(2**r, (r+1)**v)
            assert bound(r+1, v+1) == bound(r, v+1)+q
            length = cap(k, q, c(n), k)
            old = 11+2**k*(4*(2*2**r+1)**k+2)
            g = 2*((1+6*2**k)*(h+1))**k*(2*q+1)**degree(k)
            assert g <= 2*(old*(h+1))**k
            digits = h+1+bits(g)
            assert length <= (n+1)*g and bits(length) <= digits
            base, gate, vertex, rate = cost(n, (n+1)*g, digits)
            current, _, _, syntax = cost(n, length, bits(length))
            assert current <= base and length*syntax <= (n+1)*g*rate
            once = cost(0, 0, digits)[0]
            for e in (0, n, n*n*3):
                charge, raw, per_vertex, _ = directory_price(n, e, h)
                assert charge+base == e*raw+n*(per_vertex+g*gate+vertex)+g*gate+once
                assert charge+base+(n+1)*g*rate == (
                    e*raw+n*(per_vertex+g*(gate+rate)+vertex)+g*(gate+rate)+once)
                stats['prices'] += 1
            stats['coefficients'] += 1
    return stats


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    print('VC restriction', dict(families()))
    print('active roles', dict(growth()))
    print('writer costs', dict(charges()))
