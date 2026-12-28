"""Bounded arithmetic and cut checks for the unpruned writer. Run with python3 -B."""
from collections import Counter
from itertools import permutations, product
from math import comb

from check_archive import c
from check_keys import plan, draw
from check_levels import directory_price
from check_moment_width import screen
from check_rank_scale import scale
from check_shores import rank
from check_trace import degree
from check_walk_tail import prices

bits = int.bit_length


def visit(raw, vs, d, k, stats):
    """Count a full branching tree, allowing the variable at every singleton."""
    if not d:
        assert len(vs) <= 1
        return [1]*(k+1), [1, 6]+[1]*(k-1), 0, 0, 0, True, 0
    s, t = vs[:len(vs)//2], vs[len(vs)//2:]
    x, size_x, qx, rx, vx, bx, tx = visit(raw, s, d-1, k, stats)
    y, size_y, qy, ry, vy, by, ty = visit(raw, t, d-1, k, stats)
    colors = {frozenset()}
    q, r = max(qx, qy), max(rx, ry)
    for m, n in ((s, t), (t, s)):
        rows = {frozenset(raw[v]).intersection(n) for v in m}
        q, r = max(q, len(rows)), max(r, rank(rows, n))
        colors.update(rows)
    b = len(colors)
    assert 1 <= b <= 2*q+1 and q <= 2**r
    mass, counts = [], []
    for a in range(k+1):
        no_split = x[a]+y[a]
        m = max(no_split, b**a*(x[a-1]+y[a-1])) if a >= 2 else no_split
        length = 1
        if a:
            for j in range(a+1):
                reports = b**a if 0 < j < a else 1
                length += comb(a, j)*(2+reports*(size_x[j]+size_y[a-j]+2))
        mass.append(m)
        counts.append(length)
        assert length <= m*((1+6*2**k)*(d+1))**a
        assert m <= (1 << d)*(2*q+1)**degree(a)
        stats['arity_checks'] += 1
    assert sorted(mass) == mass
    volume, band, tax = vx+vy, bx and by, tx+ty
    if b > 1:
        band = not (vx or vy)
        volume, tax = 1 << d, (1 << d)*(b**k-1)
    assert volume <= 1 << d
    assert tax <= volume*((2*q+1)**k-1)
    if band:
        assert mass[k] == (1 << d)+tax
    return mass, counts, q, r, volume, band, tax


def hosts(stats):
    for n in range(5):
        vs = tuple(reversed(range(n)))
        arcs = tuple(permutations(vs, 2))
        for mask in range(1 << len(arcs)):
            raw = [[] for _ in vs]
            for i, (x, y) in enumerate(arcs):
                if mask >> i & 1:
                    raw[x].extend([y]*(1+i % 2))
            for k in (2, 3, 5, 6, 8):
                mass, sizes, q, r, _, band, _ = visit(raw, vs, c(n), k, stats)
                g = (2*q+1)**degree(k)
                assert mass[k] <= (1 << c(n))*g
                if k >= 5:
                    allowance = sum(map(len, raw))*max(1, r)+(n+1)*scale(max(1, r), k-2)
                    stats.update(local_fit=mass[k] <= (1 << c(n))+allowance,
                                 uniform_fit=(1 << c(n))*g <= (1 << c(n))+allowance)
                if n <= 3 and k <= 3:
                    tree = plan(raw, vs, Counter())[0]
                    code = draw(tree, n, k, Counter())[0]
                    assert len(code) <= sizes[k]
                    if n >= 2:
                        assert len(tree[1])**k <= len(code)
                    stats.update(emitted=1, instructions=len(code))
                stats.update(cases=1, band=band, strict=mass[k] < (1 << c(n))*g)
            stats['hosts'] += 1


def matchings(stats):
    for r in range(1, 33):
        n = 2*r
        raw = [[(x+r) % n] for x in range(n)]
        for p in range(3, 10):
            k = 2+p
            m, size, q, actual, v, band, tax = visit(raw, tuple(range(n)), c(n), k, stats)
            assert q == actual == r and band and v == 1 << c(n)
            assert m[k] == v+tax == v*(2*r+1)**k
            target = n*r+(n+1)*scale(r, p)
            assert r*target < (2*r+1)**k <= size[k]
            stats['matchings'] += 1
    # An isolated dyadic block of matching edges among isolates.
    # Smaller explicit instances and a symbolic count on larger padded hosts.
    for r, p in product((1, 2, 4, 8, 16), (3, 4, 6)):
        block, k = 2*r, p+2
        tax = block*((block+1)**k-1)
        n = block
        while tax > block*r+(n+1)*scale(r, p):
            n *= 2
        assert n > block and tax > block*r+(n//2+1)*scale(r, p)
        assert n*((2*r+1)**degree(k)-1) > block*r+(n+1)*scale(r, p)
        if n <= 512:
            raw = [[(x+r) % block] if x < block else [] for x in range(n)]
            m, _, _, actual, v, band, paid = visit(raw, tuple(range(n)), c(n), k, stats)
            assert band and actual == r and v == block and m[k] == n+tax and tax == paid
            stats['explicit_blocks'] += 1
        stats['padded_blocks'] += 1


def charges(stats):
    for n, M, p in product((0, 1, 2, 7, 8, 31, 64, 257), (1, 3, 256), range(3, 8)):
        k, h, u = 2+p, bits(n), bits(M)
        b, t, screen_fee = screen(n, M, p, Counter())[4:7]
        H = ((1+6*2**k)*(h+1))**k
        for r, e in product((1, 2, 3, 8, 31, 256), (0, n, n*n+17)):
            T = scale(r, p)
            target = e*r+(n+1)*T
            g = (3+T+e*r//(n+1))*H
            length, z = (n+1)*g, target*4*H
            assert ((1 << c(n))+target)*H <= length <= z
            assert max(n+1, e) <= z
            D = h+1+bits(3)+1+p*bits(r)+bits(e)+bits(r)+bits(H)
            assert h+1+bits(g) <= D
            directory, raw, vertex, _ = directory_price(n, e, h)
            unit, port = 2*h+3, bits(k)+h
            event = (k+1)*(8*unit+2*(h+1)+k+2)
            fixed = n+1+3*n*h+(7*h+1)*n+20*(n+1)
            for d in (h+1+bits(g), D):
                a, idx = port+d+1, d+1
                wire, _, step, point, shared, each, _ = prices(b, t, a, idx, u, k*n)
                frame = 2+3*a+2*b
                opening = idx+frame+1+2*idx+1
                edge = d+(3+t)*(d+3+port+3*d+1)
                base = (opening+idx+1+screen_fee+t*(2*wire+b+2+wire+idx+2
                        +2*(idx+frame+1))+shared+port+1)
                copy = 2*(port+t+2)+3*port+1
                site = screen_fee+2*k*t*wire+k*(t*point+each+copy)
                gate = opening+t*(2*wire+step)
                key = (directory+fixed*unit+length*(h+1)*event+length*edge
                       + base + n*site + length*gate)
                once = 21*unit+base
                row = (22+10*h)*unit+vertex+site
                node = (h+1)*event+edge+gate
                assert key == once+e*raw+n*row+length*node
                F = 2*(k*n+length+1)*b+(length+1)*frame+idx
                J = max(b*t, k*n*(t+1))
                passes = 3*F+3*J+2+t*9*F+9*J
                f, j = 2*(k+2)*b+2*frame+idx, b*t+k*(t+1)
                assert F <= z*f and J <= z*j
                rate = once+raw+row+node+3*f+3*j+2+t*9*f+9*j
                assert key+passes <= z*rate
                if d == h+1+bits(g):
                    first = key+passes
                assert first <= z*rate
            stats['charges'] += 1


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    counts = Counter()
    hosts(counts)
    matchings(counts)
    charges(counts)
    print('local cuts', dict(counts))
