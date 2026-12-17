#!/usr/bin/env python3
"""Exact linear-size quotient connectivity checker for the residue-31 rule."""
from bisect import bisect_right
import argparse
from residue31_rule import DOMINOES, ENDS, SWITCH, path_for

# Horizontal bit at (i, j) is parity of i+floor(j/20)+OUTER_PHASE[j%20].
OUTER_PHASE = (1,0,1,0,0,1,1,0,0,1,0,1,1,0,0,1,0,1,1,0)


def compact(a, caps=True):
    assert a >= 31 and a % 40 == 31
    m = a * a + 400
    k = (11 * m - a) // 20

    def point(i, j):
        return (i + j*k) % m

    ends = [point(i, j) for i, j in ENDS]
    extra = [point(i, j+d) for i, j in DOMINOES for d in (0, 1)]
    outer = sorted([(0, 1)] + [((x+1) % m, 1) for x in extra]
                   + [((x+1) % m, 0) for x in ends])
    inner = sorted([(0, 1)] + [(-(x+1)*k % m, 1) for x in extra])
    starts = [(r*k % m, (a-1-r)//20) for r in range(1, 20)]
    starts.append((m, (a-1)//20))

    def rim(side, x):
        # Edge in the positive direction from index x.
        if not side:
            t = (x+1) % m
            if t >= m-a+1:
                return 1
            v, w = outer[bisect_right(outer, (t, 1))-1]
        else:
            t = -(x+1)*k % m
            v, w = inner[bisect_right(inner, (t, 1))-1]
            for R, Q in starts:
                q = max(0, (R-t+a-1)//a)
                if q <= Q:
                    v = max(v, R-q*a)
        return w ^ ((t-v) & 1)

    # In the cap ladder label the top row by its column plus 20, so all
    # inner connections have equal labels across the three participating rows.
    left, right = -a+21, -25
    shrink_caps = caps and left <= right
    assert not shrink_caps or (right-left+1) % 2 == 0
    cells = {}
    for j in range(a+20):
        if j >= a:
            col = range(-20, 0)
        elif 2 <= j <= a-2:
            col = (-a, *range(-22, 0))
        else:
            col = range(-a, 0)
        for i in col:
            if shrink_caps and j in (0, 1, a-1):
                label = i+20 if j == a-1 else i
                if left <= label <= right:
                    continue
            cell = point(i, j)
            assert cell not in cells
            cells[cell] = (i, j)

    def edge(u, v):
        return (min(u,v), max(u,v))

    def static_edges():
        for x in cells:
            for side, d in enumerate((1, k)):
                y = (x+d) % m
                if y in cells and rim(side, x):
                    yield edge(side*m+x, side*m+y)
            if x < m-a and x not in extra:
                yield (x, m+x)

    es = set(static_edges())
    w = [side*m+point(i,j) for side,i,j in SWITCH]
    for h, (u,v) in enumerate(zip(w, w[1:]+w[:1])):
        assert u%m in cells and v%m in cells
        e = edge(u, v)
        assert (e in es) == bool(h % 2)
        es.symmetric_difference_update((e,))

    for j in range(2, a-2, 2):
        h, r = divmod(j, 20)
        p0 = (-a+h+OUTER_PHASE[r]) & 1
        row = j if p0 else j+1
        e = edge(point(-a,row), point(-22,row))
        assert e not in es
        es.add(e)

    if shrink_caps:
        # Both outer cap-ladder ports are on the same row; positive edge
        # parity is x for row 1 and x+1 for the shifted top row.
        delta, row = (0,1) if (left-1) % 2 else (-20,a-1)
        cap_edges = (edge(point(left-1,0), point(right+1,0)),
                     edge(point(left-1+delta,row), point(right+1+delta,row)))
        for e in cap_edges:
            assert e not in es and all(x in cells for x in e)
            es.add(e)

    G = {side*m+x: [] for x in cells for side in (0,1)}
    for x,y in es:
        G[x].append(y)
        G[y].append(x)
    assert all(len(adj) == (1 if x in ends else 2) for x,adj in G.items())
    p = [ends[0]]
    before = -1
    while p[-1] != ends[1]:
        nxt = [v for v in G[p[-1]] if v != before]
        assert len(nxt) == 1 and len(p) < len(G)
        before = p[-1]
        p.extend(nxt)
    assert len(p) == len(G) and len(set(p)) == len(G)
    return p, set(G)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("limit", type=int)
    ap.add_argument("--start", type=int, default=31)
    ap.add_argument("--compare", type=int, default=0,
                    help="also compare literal paths up to this a")
    args = ap.parse_args()
    count = 0
    for a in range(args.start, args.limit+1, 40):
        p, kept = compact(a)
        if a <= args.compare:
            _, _, full = path_for(a, True)
            assert [v for v in full if v in kept] == p
        count += 1
    print(f"{count} exact quotient paths; last a={a}, rim={a*a+400}, quotient vertices={len(p)}", flush=True)
