"""Small exhaustive checks for the direct proof in sections 118–125 and 170–171."""
from itertools import combinations, product


def graphs(n):
    edges = list(combinations(range(n), 2))
    for code in range(1 << len(edges)):
        g = [0] * n
        for i, (v, w) in enumerate(edges):
            if code >> i & 1:
                g[v] |= 1 << w
                g[w] |= 1 << v
        yield g


def bits(m):
    while m:
        yield m.bit_length() - 1
        m ^= 1 << (m.bit_length() - 1)


def independent(g, s):
    return all(not g[v] & s for v in bits(s))


def triangle_free(g, s):
    return all(independent(g, s & g[v]) for v in bits(s))


def prescribe(g, centers, p, q):
    """Color within either block red, then try all subsets at each insertion."""
    n = len(g)
    full = (1 << n) - 1
    done = centers | p | q
    red = [g[v] & ((p if p >> v & 1 else 0) | (q if q >> v & 1 else 0))
           for v in range(n)]
    blue = [g[v] & done & ~red[v] if done >> v & 1 else 0 for v in range(n)]
    for v in bits(full ^ done):
        link = g[v] & done
        part = sum(1 << w for w in bits(link) if g[v] & g[w])
        trial = part
        while not (independent(red, trial) and independent(blue, link ^ trial)):
            assert trial, (g, centers, p, q, v)
            trial = (trial - 1) & part
        red[v], blue[v] = trial, link ^ trial
        for w in bits(link):
            (red if trial >> w & 1 else blue)[w] |= 1 << v
        done |= 1 << v
    assert all(red[v] == 0 for v in bits(centers))
    for v in range(n):
        assert red[v] | blue[v] == g[v] and not red[v] & blue[v]
        for w in bits(g[v]):
            assert (red[v] >> w & 1) == (red[w] >> v & 1)
    assert triangle_free(red, full) and triangle_free(blue, full)


def small_graphs():
    for n in range(1, 7):
        count = single = pairs = shared = hard = 0
        full = (1 << n) - 1
        for g in graphs(n):
            if not all(triangle_free(g, link) for link in g):
                continue
            count += 1
            for x, y in combinations(range(n), 2):
                if not g[x] >> y & 1:
                    prescribe(g, (1 << x) | (1 << y), g[x], g[y])
                    pairs += 1
            if n <= 5:
                for t in range(1, full+1):
                    if triangle_free(g, t):
                        for x in bits(t):
                            prescribe(g, 1 << x, t ^ (1 << x), g[x])
                            single += 1
            if not triangle_free(g, full):
                continue
            # The shared pool contains two differently colored edges.
            if sum(link.bit_count() for link in g) >= 4:
                ends = [v for v in range(n) if g[v]]
                assert len(ends) >= 3
                assert any(not g[v] >> w & 1 for v, w in combinations(ends, 2))
                shared += 1
            if n >= 5 and not any(independent(g, sum(1 << v for v in tri))
                                  for tri in combinations(range(n), 3)):
                hard += 1
                for v in range(n):
                    p = full & ~g[v] & ~(1 << v)
                    assert g[v].bit_count() == 2 and p.bit_count() >= 2
                    assert all(g[a] >> b & 1 for a, b in combinations(bits(p), 2))
        assert count == (1, 2, 8, 63, 958, 27626)[n-1]
        assert hard == (12 if n == 5 else 0)
        print('order', n, 'K4-free', count, 'two centers', pairs,
              'one center', single if n <= 5 else 'skipped', 'shared pools', shared,
              'hard links', hard)


def switches():
    for n, k, first, second in ((33, 8, 29, 23), (34, 8, 30, 24),
                                  (40, 9, 36, 29), (41, 9, 37, 30)):
        types = [(q, l, r, q+l-r) for q in range(8, k+1) for l in range(q-7)
                 for r in range(n-first, q+l-(n-first)+1)]
        assert types and all(l < n-first for _, l, _, _ in types)
        minimum = n-second-1
        assert 2*4 < minimum
        # In each ordered fork xy,xz red and yz blue, the latter edge
        # has at least one common red neighbor. Treat other overlaps as zero.
        before = after = 0
        for x, y, z in product(types, repeat=3):
            if x[3]+y[3] < minimum or x[3]+z[3] < minimum or y[2]+z[2] < minimum+1:
                continue
            before += 1
            for a, b in ((x, y), (x, z)):
                if a[3]+b[3] == minimum:
                    assert a[2]+b[2]-2 < minimum
                    break
            else:
                after += 1
        assert not after and (before > 0) == (k == 9)
        print('residual', n, 'high types', len(types), 'forks before', before, 'after', after)


def anchors():
    for j in (0, 1):
        pair, star = 47+j, 40+j
        assert 62+j-15 == pair and 62+j-22 == star
        assert 33+j+7-2*8 >= 23+j and 40+j+7-2*9 >= 29+j
        for q in range(10):
            keep = 0 if q <= 4 else 1 if q <= 6 else 2 if q <= 8 else 3
            assert pair-1-q+keep >= (41+j if q <= 7 else 40+j)
        second = pair-1-9+2
        assert second == 39+j and 10-1-2 == 7
        for d in range(8):
            if d <= 5:
                assert second-1-d+int(d == 5) >= 34+j
            else:
                assert second-1-d+2 >= 33+j
                if d-4 <= 2:
                    assert second-1-d+1 >= 33+j
        assert star-6 >= 34+j and all(star-a+3 >= 41+j for a in (1, 2))
    # Fix the first edge. Either the second side is independent or there
    # must be a cross nonedge. Test every labeled completion on four vertices.
    allowed = 0
    for g in graphs(4):
        if not g[0] & 2 or not all(triangle_free(g, link) for link in g):
            continue
        allowed += 1
        assert independent(g, 12) or any(not g[w] >> r & 1
                                         for w in (0, 1) for r in (2, 3))
    assert allowed == 31
    print('anchor costs, cross choices and exchange sizes passed')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    switches()
    anchors()
    small_graphs()
