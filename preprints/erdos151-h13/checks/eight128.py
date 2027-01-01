"""Five blanks, twenty private vertices and 39 incidences at 128 edges."""
from collections import Counter, defaultdict
from itertools import combinations, product


def profiles():
    # P sums ambient degree above five on B, K on Z, Q on both.
    # The weight is ten on nine vertices, one triple and eight doubles.
    assert 39 - (34-5) == 10 and 34-5-20 == 9
    assert 24*9 + 3*256 - 816 - (50+32+5-52) == 133
    assert 3*45 - 133 == 2
    checked = 0
    by_shape = defaultdict(list)
    counts = Counter()
    for i in (0, 1):
        for a in range(6+i):
            z = 8-a
            for n in range(0, z*z//2+1, 2):
                for f in range(z*(2+i)+1):
                    m = n+2*f
                    w = 4*a+m
                    if w < 38+4*i:
                        continue
                    for q in range((w-2-5*i)//3+1):
                        if 6*m > 120+4*q:
                            continue
                        for p in range(q+1):
                            checked += 1
                            k = q-p
                            if k > 2*z or f > k+z*i:
                                continue
                            if a*(a-1)+2*f > 2*z+2*(a-1)*p:
                                continue
                            if not i and z in (4, 5) and n >= 2*z:
                                assert f > a*(z-3)
                                assert 2*k+2*z < 2*f+n+4
                                tag = 'cycle'
                            elif not i:
                                assert z == 4 and n >= 6 and f >= 8 and p <= 4
                                tag = 'path'
                            elif z == 4:
                                assert n >= 6 and f >= 9
                                assert n != 6 or (f >= 10 and p <= 5)
                                tag = 'star4'
                            else:
                                assert z == 3 and n >= 4 and f >= 9
                                tag = 'star3'
                            counts[tag] += 1
                            by_shape[i, a, n, f].append((p, k))
    assert checked == 706 and len(by_shape) == 11
    assert counts == dict(cycle=17, path=1, star4=13, star3=2)
    print('comparisons', checked, 'tuples', sum(counts.values()), 'shapes', len(by_shape))
    print('cases', sorted(counts.items()))
    return by_shape


def graphs(z, n):
    for edges in combinations(combinations(range(z), 2), n//2):
        adj = [0]*z
        for u, v in edges:
            if adj[u] & adj[v]:
                break
            adj[u] |= 1 << v
            adj[v] |= 1 << u
        else:
            yield adj


def layouts(adj, a, f, i):
    # Each member of B has an independent neighborhood in Z.
    # List every ordered choice, including repetitions and empty sets.
    z = len(adj)
    sets = [s for s in range(1 << z)
            if all(not (s >> v & 1 and s & row) for v, row in enumerate(adj))]
    for rows in product(sets, repeat=a):
        if sum(map(int.bit_count, rows)) != f:
            continue
        hits = [sum(s >> v & 1 for s in rows) for v in range(z)]
        if max(hits) <= 2+i:
            yield rows, hits


def replay(by_shape):
    # Direct pair tests use no case split and no global cycle or star bound.
    # In the dual of x a nonadjacent pair leaves at most 17 vertices after
    # deleting its two closed neighborhoods. Ignore any additional common
    # neighbors beyond those visible in Z.
    graphs_seen = layouts_seen = side_tests = dual_tests = 0
    for (i, a, n, f), choices in sorted(by_shape.items()):
        z = 8-a
        side_pairs = list(combinations(range(a), 2))
        for adj in graphs(z, n):
            graphs_seen += 1
            nonedges = [(u, v, (adj[u] & adj[v]).bit_count())
                        for u, v in combinations(range(z), 2) if not adj[u] >> v & 1]
            for rows, hits in layouts(adj, a, f, i):
                layouts_seen += 1
                for p, k in choices:
                    # Two members of B share x as well as any common contacts.
                    for b in product(range(3), repeat=a):
                        if sum(b) != p:
                            continue
                        side_tests += 1
                        if any(1+(rows[u] & rows[v]).bit_count() > b[u]+b[v]
                               for u, v in side_pairs):
                            continue
                        for h in product(*(range(max(0, t-i), 3) for t in hits)):
                            if sum(h) != k:
                                continue
                            dual_tests += 1
                            d = [5+h[v]-hits[v] for v in range(z)]
                            assert any(28-i-2-d[u]-d[v]+common > 17
                                       for u, v, common in nonedges)
    assert (graphs_seen, layouts_seen) == (155, 754)
    assert (side_tests, dual_tests) == (29124, 7404)
    print('shape-graph pairs', graphs_seen, 'labeled layouts', layouts_seen)
    print('side assignments', side_tests, 'dual assignments', dual_tests, 'survivors', 0)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    replay(profiles())
