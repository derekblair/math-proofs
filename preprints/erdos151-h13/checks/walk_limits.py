"""Check the weighted walks, the two small induced graphs and the census."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from rare_limits import current as before
from triple_partitions import external_pass


def deficits():
    # Tight deletion at a six. Group the walks by their last vertex,
    # allowing the single retained five to contribute two extra units.
    degrees = range(5, 9)
    for d in degrees:
        for r in range(5, min(7, d)+1):
            assert (d-r)*(8-d) <= (d == 7)+2*(r == 5)
    floors = dict(zip(degrees, (93, 83, 74, 65)))
    limits = {}
    for e in range(126, 131):
        # Group instead by middle vertex. Subtract two for the return.
        rows = [row for row in combinations_with_replacement(degrees, 6)
                if sum(row) == e-83]
        lower = min(sum(max(0, floors[d]+8*d-e-2) for d in row) for row in rows)
        assert lower >= 893-7*e
        limits[e] = max(0, lower-2)
    assert limits == {126: 9, 127: 2, 128: 0, 129: 0, 130: 0}
    print('minimum sevens at a tight six', limits)

    kept = []
    for a, b, c in product(range(7), range(11), range(21)):
        hist = (a, b, c, 34-a-b-c)
        if a+b < 6 or sum(i*d for i, d in zip(hist, degrees)) != 252:
            continue
        assert c < limits[126]
        # No six leaves 83 edges. Sum the local demands and compare
        # with the exact supply from the degree histogram.
        demand = sum(i*(floors[d]+(d == 6)+8*d-126) for i, d in zip(hist, degrees))
        supply = sum(i*d*(8-d) for i, d in zip(hist, degrees))
        if demand <= supply:
            kept.append((hist, supply-demand))
    assert kept == [((0, 6, 8, 20), 0)]
    print('degree counts (5,6,7,8) and slack', kept)


def sixes():
    # Exhaust all labeled graphs on the sixes using adjacency masks.
    pairs = list(combinations(range(6), 2))
    counts = Counter()
    for mask in range(1 << len(pairs)):
        adj = [0]*6
        for bit, (u, v) in enumerate(pairs):
            if mask >> bit & 1:
                adj[u] |= 1 << v
                adj[v] |= 1 << u
        deg = [x.bit_count() for x in adj]
        if max(deg) > 3 or any((adj[u] & adj[v]).bit_count() >
                               (0 if adj[u] >> v & 1 else 2) for u, v in pairs):
            continue
        m = sum(deg)
        links = sum(6-2*d for d in deg)
        n = 8*4-2*links
        assert n+40 == 4*m
        if n < 0:
            continue
        counts[m] += 1
        # The eights see either one six and one seven or three sevens.
        singles = 6*6-m-links
        assert 8*7-n-links == singles+3*(20-singles)
        if n == 0:
            assert m == 10 and singles == 10 and singles > 8
            continue
        assert m in (12, 14)
        # Check the one-block conclusion directly, without the block bound.
        seen = 1
        for _ in range(5):
            for v in range(6):
                if seen >> v & 1:
                    seen |= adj[v]
        assert seen == 63
    assert counts == {10: 1647, 12: 1320, 14: 360}
    print('graphs on sixes before the independent-eight test', dict(sorted(counts.items())))


def sevens():
    # Enumerate triangle-free graphs on eight labeled vertices with
    # internal degrees 0, 2 or 4. A missed vertex has degree four.
    def extend(adj, v, left):
        if sum(a.bit_count() % 2 for a in adj[v:]) > 2*left:
            return
        if v == 8:
            if not left:
                yield sum(a.bit_count() == 4 for a in adj)
            return
        for d in (0, 2, 4):
            more = d-adj[v].bit_count()
            if not 0 <= more <= left:
                continue
            for new in combinations(range(v+1, 8), more):
                if any(adj[u] & adj[v] or adj[u].bit_count() >= 4 for u in new):
                    continue
                nxt = adj.copy()
                for u in new:
                    nxt[u] |= 1 << v
                    nxt[v] |= 1 << u
                yield from extend(nxt, v+1, left-more)

    for edges, expected in [(4, {0: 210}), (8, {0: 2835, 1: 5040, 2: 420})]:
        counts = Counter(extend([0]*8, 0, edges))
        assert counts == expected and max(counts) <= 2
        assert 3*4-2 > edges
        print('graphs on sevens with', edges, 'edges by misses', dict(sorted(counts.items())))


def current(e):
    for t, p, s in before(e):
        if e != 126 or s+2*t+p <= 73:
            yield t, p, s


def census():
    intervals = [(48, 48), (46, 48), (44, 48), (42, 48),
                 (42, 48), (42, 47), (42, 46), (43, 45)]
    removed = {(t, 74-2*t-s, s) for t, (lo, hi) in enumerate(intervals, 1)
               for s in range(lo, hi+1)}
    assert len(removed) == 37 and all(map(external_pass, removed))
    assert all(s > 36+2*2 or 2*t+p > 32 for t, p, s in removed)
    source, external = [], []
    for e in range(126, 131):
        old, new = set(before(e)), set(current(e))
        assert new == old-(removed if e == 126 else set())
        if e == 126:
            assert old-new == removed
        source.append(len(new))
        external.append(sum(map(external_pass, new)))
    assert source == [361, 369, 293, 194, 91] and sum(source) == 1308
    assert external == [360, 367, 291, 193, 91] and sum(external) == 1302
    print('source', source, sum(source), 'external', external, sum(external))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    deficits()
    sixes()
    sevens()
    census()
