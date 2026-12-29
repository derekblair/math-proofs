"""Use carry columns for child counts and branch selection.

Run with python3 -B. Check both directions of every split, including
empty shores. Keep the integer power and dense rank in the oracle only.
"""
from collections import Counter
from itertools import product
from random import Random
from unittest.mock import patch

import check_cut_stream as stream
from check_bias_readback import adc
from check_cut_head_bank import Bank
from check_cut_odd import screen
from check_cut_padding import padded
from check_cut_panel_words import factors, route
from check_cut_pivot import depth, rank


def choose(n, p, bound, m, t, k, i, stats):
    w = (2*n+bound).bit_length()*(p//2+1)+1
    cells = 0

    def add(x, y, carry=0, compare=False):
        nonlocal cells
        z, cost = adc(w, x, y, carry)
        cells += cost
        assert compare or z < 1 << w
        return z

    child = add(k, i)
    span = add(child, i, 1)
    size = add(m, t)
    limit = 1
    for _ in range(p//2):
        z = 0
        for j in reversed(range(w)):
            z = add(add(z, z), limit if span >> j & 1 else 0)
        limit = z
    direct = add(size, (1 << w)-1-limit, 1, True) < 1 << w
    assert (child, span, size) == (k+i, k+2*i+1, m+t)
    assert span <= bound and limit == span**(p//2)
    assert direct == (m+t < limit)
    assert cells == 4*w+(p//2)*2*w*w
    stats.update(tests=1, columns=cells, direct=direct, moments=not direct,
                 ties=size == limit, exact=span == bound, empty=min(m, t) == 0)
    return child, direct


def census():
    stats = Counter()
    for n in range(5):
        bound = (depth(n)+1)*n+1
        for p, m, t, i in product((3, 4, 5, 6), range(n+1), range(n+1), range(n+1)):
            for k in range(bound-2*i):
                choose(n, p, bound, m, t, k, i, stats)
    for b in (4, 8, 16, 31):
        for n in (2**b-1, 2**b, 2**b+1):
            for p in (3, 6, 11):
                choose(n, p, 2*n+1, n, n, 0, n, stats)
    assert stats['ties'] and stats['direct'] and stats['moments'] and stats['exact']
    print('Word decisions', dict(stats), flush=True)


def evaluate(raw, order, p, primes):
    n = len(order)
    h = depth(n)
    bound = (h+1)*n+1
    w = (2*n+bound).bit_length()*(p//2+1)+1
    expected = 2*((1 << h)-1)
    bill = expected*(4*w+(p//2)*2*w*w)
    adj, counts = list(map(set, raw)), Counter()
    panels = route(raw, order, counts)
    bank = Bank(n, (sum(map(len, raw))+n)*n.bit_length(), Random(182106))
    stats, traffic, roots = Counter(), Counter(), []

    def checked(size, rows, counters):
        assert size == bank.n
        before = traffic['id_columns']
        events = bank.check(0, rows, traffic)
        counters['id_columns'] += traffic['id_columns']-before
        return iter(events)

    def visit(vs, d, k, oracle, q):
        assert k == oracle and k+(d+1)*n+1 <= bound
        if not d:
            assert len(vs) <= 1
            return
        left, right = vs[:len(vs)//2], vs[len(vs)//2:]
        for s, t in ((left, right), (right, left)):
            rational, cols = factors(panels, adj, s, t, q, q.bit_length(), counts)
            child, direct = choose(n, p, bound, len(s), len(t), k, len(cols), stats)
            r = rank([adj[x] for x in s], t, q)
            assert len(cols) == r <= rational
            assert direct == (len(vs) < (oracle+2*r+1)**(p//2))
            stats['drops'] += r < rational
            if d == h:
                roots.append((q, r, direct))
            visit(s, d-1, child, oracle+r, q)

    with patch.object(stream, 'checked', checked):
        for j, q in enumerate(primes, 1):
            visit(order, h, 0, 0, q)
            assert stats['tests'] == j*expected and stats['columns'] == j*bill
    assert stats['tests'] == counts['blocks'] == counts['panels']*len(primes)
    print('Routed decisions', dict(stats, n=n, w=w, per_prime=bill), flush=True)
    return stats, roots


def main():
    census()
    # The root matrix J-I loses one pivot modulo 3, reversing the branch.
    raw = [[y for y in range(8) if x % 4 != y % 4] for x in range(8)]
    stats, roots = evaluate(raw, list(range(8)), 3, [3, 5])
    assert stats['drops'] == 2 and roots == [(3, 3, False)]*2+[(5, 4, True)]*2
    n, p = 5, 3
    raw = [[y for y in range(n) if y != x and (x, y) != (2, 3)] for x in range(n)]
    raw[1].extend([0, 3])
    order = [4, 1, 0, 3, 2]
    ext, _ = padded(raw, order, p, Counter())
    qs = screen(depth(2*n**(p+2)+1))[0]
    stats, _ = evaluate(ext, order+[n+x for x in order], p, qs)
    assert (stats['direct'], stats['moments']) == (234, 156)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    main()
