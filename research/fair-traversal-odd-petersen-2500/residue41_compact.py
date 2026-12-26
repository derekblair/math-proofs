#!/usr/bin/env python3
"""Exact linear-size quotient connectivity checker for the residue-41 rule."""
from bisect import bisect_right
import argparse
from phase_exact import build, classes
from verify import check

B=24
DOMINOES=((-3,7),(-2,1),(-2,11),(3,2),(4,6),(5,12))
ENDS=((3,14),(4,19))
SWITCHES=(
 ((0, 1, 3), (0, 2, 3), (1, 2, 3), (1, 2, 2), (0, 2, 2), (0, 1, 2), (1, 1, 2), (1, 1, 3)),
 ((0, 1, 6), (0, 0, 6), (1, 0, 6), (1, 0, 7), (0, 0, 7), (0, 1, 7), (1, 1, 7), (1, 1, 6)),
 ((0, 1, 12), (0, 2, 12), (1, 2, 12), (1, 2, 13), (0, 2, 13), (0, 1, 13), (1, 1, 13), (1, 1, 12)),
 ((1, 2, 3), (0, 2, 3), (0, 3, 3), (1, 3, 3), (1, 3, 2), (0, 3, 2), (0, 2, 2), (1, 2, 2)),
 ((0, -1, 6), (0, -2, 6), (1, -2, 6), (1, -2, 5), (0, -2, 5), (0, -1, 5), (1, -1, 5), (1, -1, 6)),
 ((0, 3, 12), (0, 4, 12), (1, 4, 12), (1, 4, 13), (0, 4, 13), (0, 3, 13), (1, 3, 13), (1, 3, 12)),
 ((0, 4, 11), (0, 3, 11), (1, 3, 11), (1, 3, 10), (0, 3, 10), (0, 4, 10), (1, 4, 10), (1, 4, 11)),
 ((1, 0, 20), (1, 0, 21), (0, 0, 21), (0, 1, 21), (0, 2, 21), (0, 3, 21), (1, 3, 21), (1, 3, 20), (1, 3, 19), (1, 3, 18), (0, 3, 18), (0, 2, 18), (0, 1, 18), (0, 0, 18), (1, 0, 18), (1, 0, 19)),
 ((0, 1, 20), (0, 2, 20), (1, 2, 20), (1, 2, 21), (0, 2, 21), (0, 1, 21), (1, 1, 21), (1, 1, 20)),
)

def literal(a):
    m,k,p,q,G=build(a,B,DOMINOES,ENDS)
    parts=[len(classes(G))]
    for cyc in SWITCHES:
        W=[side*m+(i+j*k)%m for side,i,j in cyc]
        assert len(W)==len(set(W))
        for h,(u,v) in enumerate(zip(W,W[1:]+W[:1])):
            assert (v in G[u])==bool(h%2)
            assert (u%m==v%m if u//m!=v//m else (v-u)%m in
                    ((k,m-k) if u>=m else (1,m-1)))
        for u,v in zip(W,W[1:]+W[:1]):
            G[u]^={v};G[v]^={u}
        parts.append(len(classes(G)))
    assert parts==list(range(10,0,-1))
    path=[p]
    prev=-1
    while path[-1]!=q:
        (v,)=G[path[-1]]-{prev}
        prev=path[-1];path.append(v)
        assert len(path)<=2*m
    h=sum(v//m!=u//m for u,v in zip(path,path[1:]))
    assert h==m-a-40 and 3*h>=2*m-1
    check(m,min(k,m-k),path,h)
    return path

# Horizontal bit at (i, j) is parity of i+floor(j/24)+OUTER_PHASE[j%24].
OUTER_PHASE = (1,0,0,1,1,0,0,1,1,0,1,0,0,1,0,1,0,1,0,1,1,0,1,0)


def compact(a, caps=True):
    assert a >= 41 and a % 48 == 41
    m = a * a + B*B
    k = (17 * m - a) // B

    def point(i, j):
        return (i + j*k) % m

    ends = [point(i, j) for i, j in ENDS]
    extra = [point(i, j+d) for i, j in DOMINOES for d in (0, 1)]
    outer = sorted([(0, 1)] + [((x+1) % m, 1) for x in extra]
                   + [((x+1) % m, 0) for x in ends])
    inner = sorted([(0, 1)] + [(-(x+1)*k % m, 1) for x in extra])
    starts = [(r*k % m, (a-1-r)//B) for r in range(1, B)]
    starts.append((m, (a-1)//B))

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
    left, right = -a+B+1, -B-5
    shrink_caps = caps and left <= right
    assert not shrink_caps or (right-left+1) % 2 == 0
    cells = {}
    for j in range(a+B):
        if j >= a:
            col = range(-B, 0)
        elif 2 <= j <= a-2:
            col = (-a, *range(-B-2, 0))
        else:
            col = range(-a, 0)
        for i in col:
            if shrink_caps and j in (0, 1, a-1):
                label = i+B if j == a-1 else i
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
    for cyc in SWITCHES:
        w = [side*m+point(i,j) for side,i,j in cyc]
        for h, (u,v) in enumerate(zip(w, w[1:]+w[:1])):
            assert u%m in cells and v%m in cells
            e = edge(u, v)
            assert (e in es) == bool(h % 2)
            es.symmetric_difference_update((e,))

    for j in range(2, a-2, 2):
        h, r = divmod(j, B)
        p0 = (-a+h+OUTER_PHASE[r]) & 1
        row = j if p0 else j+1
        e = edge(point(-a,row), point(-B-2,row))
        assert e not in es
        es.add(e)

    if shrink_caps:
        # Both outer cap-ladder ports are on the same row; positive edge
        # parity is x for row 1 and x+1 for the shifted top row.
        delta, row = (0,1) if (left-1) % 2 else (-B,a-1)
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
    ap.add_argument("--start", type=int, default=41)
    ap.add_argument("--compare", type=int, default=0,
                    help="also compare literal paths up to this a")
    args = ap.parse_args()
    count = 0
    for a in range(args.start, args.limit+1, 48):
        p, kept = compact(a)
        if a <= args.compare:
            full = literal(a)
            assert [v for v in full if v in kept] == p
        count += 1
    print(f"{count} exact quotient paths; last a={a}, rim={a*a+B*B}, quotient vertices={len(p)}", flush=True)
