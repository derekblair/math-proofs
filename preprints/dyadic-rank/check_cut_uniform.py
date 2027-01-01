"""Uniform signed profile test. Run with python3 -B and assertions.

A fresh-value reverse trace shares a numbered heap with raw support,
pivots, coordinate arrays and tensor tiles. Factor and operand addresses
are generated inside the run. Only the fixed pattern templates, tensor,
control stack, immutable input, prime sieve and last two output spans
live outside that heap. Compare to independent integer enumeration.
"""
from collections import Counter
from functools import lru_cache
from math import factorial, prod
from random import Random
from unittest.mock import patch

import check_cut_bank_reserve as reserve
import check_cut_word_pivot as arithmetic
from check_cut_bank_acquire import encode
from check_cut_bank_finish import Finish
from check_cut_bank_translate import Slab
from check_cut_odd import screen
from check_cut_quotient import reference
from check_cut_uniform_pivot import Graph, factor
from check_cut_uniform_square import Heap, Trace
from check_rank_scale import scale
from check_tiled import coefficients


def partitions(p):
    """Each pattern of equality once, with its signed multiplicity."""
    def visit(i, blocks):
        if i == p:
            yield blocks, prod((-1)**(len(b)-1)*factorial(len(b)-1) for b in blocks)
            return
        for j, block in enumerate(blocks):
            yield from visit(i+1, blocks[:j]+(block+(i,),)+blocks[j+1:])
        yield from visit(i+1, blocks+((i,),))
    yield from visit(0, ())


def contract(t, s, u, origin, columns, R, p, weights, stats):
    """columns indexed by ordinal, role, coordinate and side."""
    m = t.m

    def get(x, role, a, side):
        return m[columns+2*(((x-origin)*p+role)*R+a)+side]

    def feature(xs, side, k, d, e):
        z = len(xs)
        a, b = m.reserve(d*z), m.reserve(z*e)
        for j, x in enumerate(xs):
            for i in range(d):
                acc, v = weights(side, x), i
                for role in range(k):
                    v, digit = divmod(v, R)
                    acc = t.mul(acc, get(x, role, digit, side))
                m[a+i*z+j] = acc
            for i in range(e):
                acc, v = t.one, i
                for role in range(k, p):
                    v, digit = divmod(v, R)
                    acc = t.mul(acc, get(x, role, digit, side))
                m[b+j*e+i] = acc
        return t.grid(a, b, d, z, e, stats)

    ans, k = t.zero, p//2
    d, e, S = R**k, R**(p-k), len(s)+len(u)
    before = m.top
    if S < d:
        for x in s:
            for y in u:
                acc = t.mul(weights(0, x), weights(1, y))
                for role in range(p):
                    dot = t.zero
                    for a in range(R):
                        dot = t.gate(dot, t.mul(get(x, role, a, 0), get(y, role, a, 1)))
                    acc = t.mul(acc, dot)
                ans = t.gate(ans, acc)
        stats['short'] += 1
        assert m.top-before == 6*len(s)*len(u)*(2+p*(2*R+1))
    else:
        X, Y = feature(s, 0, k, d, e), feature(u, 1, k, d, e)
        for i in range(d*e):
            ans = t.gate(ans, t.mul(m[X+i], m[Y+i]))
        stats.update(long=1, nontrivial=d > 1)
        tiles = sum((len(xs)+d-1)//d for xs in (s, u))*((e+d-1)//d)
        bound = S*(d+e)*(6*p+1)+14*d*e+tiles*443*48**(((d-1).bit_length()+1)//2)
        assert m.top-before <= bound
    return ans


def independent(g, t, p, blocks, weights, stats):
    m, n = g.m, g.n
    merged = m.reserve(len(blocks)*n)
    for i, block in enumerate(blocks):
        for x in range(n):
            v = t.one
            for role in block:
                v = t.mul(v, weights(role+2, x))
            m[merged+i*n+x] = v

    def visit(lo, hi, carry):
        if hi-lo < 2:
            return t.zero
        mid, answer = (lo+hi)//2, t.zero
        left, right = range(lo, mid), range(mid, hi)
        old, origin, stride, keep = carry
        for s, u in ((left, right), (right, left)):
            d, A, B = factor(g, s, u, t.q, stats)
            R = keep+2*d
            if not R:
                stats['skips'] += 1
                answer = t.gate(answer, visit(s.start, s.stop, (0, 0, 0, 0)))
                continue
            table = m.reserve(2*(hi-lo)*p*R, t.zero)

            def base(x, i):
                return table+2*((x-lo)*p+i)*R

            for i in range(len(blocks)):
                for x in range(lo, hi):
                    for a in range(keep):
                        j = old+2*(((x-origin)*p+i)*stride+a)
                        k = base(x, i)+2*a
                        m[k], m[k+1] = m[j], m[j+1]
                for a in range(d):
                    # P_u uses (U, C) and is inherited by s. P_s uses
                    # (A', V) on s times u only. Gather both by source.
                    second, first = 2*(keep+a), 2*(keep+d+a)
                    for x in s:
                        m[base(x, i)+second] = t.leaf(m[A+(x-s.start)*d+a])
                    for z in u:
                        slot = base(z, i)+first+1
                        m[slot] = t.leaf(m[B+(z-u.start)*d+a])
                        val = t.mul(m[slot], m[merged+i*n+z])
                        for y in g.row(z):
                            if lo <= y < hi:
                                j = base(y, i)+second+1
                                m[j] = t.gate(m[j], val)
                    for x in s:
                        acc = t.zero
                        for z in g.row(x):
                            if z in s:
                                acc = t.gate(acc, t.mul(m[base(z, i)+second], m[merged+i*n+z]))
                        m[base(x, i)+first] = acc
            # The extra roles are constant one only for the current
            # contraction. Nothing from these dummy rows is inherited.
            for i in range(len(blocks), p):
                for x in range(lo, hi):
                    j = base(x, i)
                    m[j], m[j+1] = t.one, t.one
            part = contract(t, s, u, lo, table, R, p, weights, stats)
            child = visit(s.start, s.stop, (table, lo, R, keep+d))
            answer = t.gate(t.gate(answer, part), child)
        return answer

    return visit(0, n, (0, 0, 0, 0))


def run(n, p, limit, src, tensor, rng, observe, stats):
    m = Heap()
    g = Graph(m, n, p, limit, src)
    s, radius = n*(2+p), (n*limit)**(2+p)
    qs, b, fee = screen((2*radius).bit_length())
    wide = 1+b*len(qs)
    slab = Slab([0]*5+[s*b, 0, s*wide], 3, 5, rng, Counter())
    finish = Finish(slab, n, p, b, wide, radius)
    mark = m.top
    for q in reversed(qs):
        m.top = mark
        t = Trace(m, q, tensor)
        w = m.top
        for i in range(s):
            value = g.weight(i)
            assert abs(value) <= limit
            t.leaf(value)

        def weights(role, x):
            return w+2*(role*n+m[g.order+x])

        out = t.zero
        st = Counter()
        for blocks, sign in partitions(p):
            a = independent(g, t, p, blocks, weights, st)
            out = t.gate(out, a, sign % q)
            st['templates'] += 1
        t.reverse(out)
        for i in range(s):
            slab.word(5, i, b, m[w+2*i+1])
        slab.audit({5: (0, s)}, {5: b})
        finish.step(q, g.weight)
        observe(q, m.a, w, out, st['rank'])
        used, r = m.top-mark, max(1, st.pop('rank', 0))
        assert used <= budget(n, g.e, p, r)
        stats.update(st)
        stats.update(rounds=1, gates=t.ops, words=used, adjoints=s, products=t.products)
    finish.compact()
    pins = [finish.read(*divmod(i, n)) for i in range(s)]
    stats.update(graphs=1, reads=m.reads, writes=m.writes, peak_sum=len(m.a),
                 signed=s, ports=slab.stats['access'], acquire=g.meter.cost,
                 sieve=fee, columns=finish.stats['columns'])
    return pins


def budget(n, e, p, r):
    # The proof uses a larger constant than is needed in these tests.
    h = max(0, n-1).bit_length()
    Q = e*r+(n+1)*scale(r, p)
    return 2308+2*n*(p+2)+factorial(p)*Q*10**7*(p+1)*(h+2)**(p+2)


def check():
    rng, stats, tensor = Random(182581), Counter(), coefficients()
    for n, p, raw in ((0, 3, []), (1, 3, [[]]), (4, 4, [[1], [3], [0], [2]]),
                      (5, 3, [[2, 3, 4, 2], [], [1, 1], [1], [1]]),
                      (5, 3, [[y for y in range(5) if y != x] for x in range(5)]),
                      (6, 4, [[1, 2, 3, 4, 4], [5], [5, 5], [5], [5], []]),
                      (8, 4, [[y for y in range(8) if x % 4 != y % 4] for x in range(8)])):
        seq = rng.sample(range(n), n)
        pairs = [(x, y) for x, row in enumerate(raw) for y in row]
        rng.shuffle(pairs)
        for x in seq:
            pairs.insert(rng.randrange(len(pairs)+1), (n, x))
        rows = [[rng.randint(-2, 2) for _ in raw] for _ in range(p+2)]
        if n == 5 and not raw[1]:
            rows = [[1]*n, [-1]*n, [0, 1, -2, 1, 1], [1, 0, 0, 2, 1], [1, 1, 2, -1, 1]]
        if n >= 6:
            pairs = [(n, x) for x in range(n)]+[(x, y) for x, row in enumerate(raw) for y in row]
            rows = [[1]*n, [-1]*n, [2]*n, [1]*n, [1]*n, [1]*n]
        total, grad, pins = reference(raw, rows, Counter())
        src = encode(n, 2, sum(rows, []), pairs)

        def observe(q, data, w, out, rank):
            if n == 8:
                assert rank == (3 if q == 3 else 4)
            assert data[out] == total % q
            assert all(data[w+2*i+1] == x % q for i, x in enumerate(grad))

        part = Counter()
        assert run(n, p, 2, src, tensor, rng, observe, part) == pins
        assert sum(pins[:n]) == total
        print('case', n, p, len(pairs)-n, total, part['rounds'], part['gates'],
              part['peak_sum'], part['signed'], flush=True)
        stats.update(part)
    assert stats['short'] and stats['nontrivial'] and stats['skips']
    print('uniform', dict(sorted(stats.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    with patch.object(reserve, 'adc', lru_cache(maxsize=262144)(reserve.adc)), \
            patch.object(arithmetic, 'adc', lru_cache(maxsize=262144)(arithmetic.adc)):
        check()
