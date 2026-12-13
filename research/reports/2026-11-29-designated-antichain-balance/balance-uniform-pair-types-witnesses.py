#!/usr/bin/env python3
"""Independent ideal-DP replay for the two sharp overlap obstructions."""
from functools import lru_cache
from itertools import combinations

def replay(m, predecessor, declared, expected, edge_set):
    n = len(predecessor)
    T = tuple(range(m))
    closure = predecessor.copy()
    for k in range(n):
        for v in range(n):
            if closure[v] >> k & 1:
                closure[v] |= closure[k]
    assert all(not (closure[v] >> v & 1) for v in range(n))
    assert all(not (closure[a] >> b & 1 or closure[b] >> a & 1) for a,b in combinations(T, 2))
    side_types = []
    next_exterior = m
    for side, ds in enumerate(declared):
        types = set()
        for omissions in ds:
            v = next_exterior
            next_exterior += 1
            missing = frozenset(t for t in T if not (closure[t] >> v & 1 or closure[v] >> t & 1))
            assert missing == frozenset(omissions)
            assert all(bool((closure[t] >> v & 1) if side == 0 else
                            (closure[v] >> t & 1)) for t in set(T) - missing)
            types.add(missing)
        side_types.append(types)
    assert next_exterior == n
    intersections = [(a,b) for side in side_types for a,b in combinations(side,2) if a & b]
    flags = {a for pair in intersections for a in pair if len(a)==2}
    assert flags == set(map(frozenset,edge_set))
    assert len(intersections) <= len(edge_set)
    cover = next(k for k in range(m+1) if any(
        all(set(s)&edge for edge in flags) for s in combinations(T,k)))
    assert cover == len(intersections)
    def total(pre):
        @lru_cache(None)
        def dp(ideal):
            if ideal == (1<<n)-1:
                return 1
            return sum(dp(ideal | 1<<v) for v, preds in enumerate(pre)
                       if not (ideal >> v & 1) and not (preds & ~ideal))
        return dp(0)
    z = total(predecessor)
    counts = []
    for a,b in combinations(T,2):
        p = predecessor.copy()
        p[b] |= 1 << a
        counts.append(total(p))
    assert (z,counts) == expected
    assert all(3*x > 2*z for x in counts)
    print(f"n={n}, T={m}, overlap pairs={len(intersections)}, cover={cover}, Z={z}, {counts}")


def case(m, lower_specs, upper_specs, expected, flags):
    T=range(m); nextv=m; D=[]; U=[]; chain=[]; dm=[]; um=[]
    for specs,side,om in ((lower_specs,D,dm),(upper_specs,U,um)):
        for count,O in specs:
            g=list(range(nextv,nextv+count)); nextv+=count
            side.extend(g);chain.append(g);om.extend([O]*count)
    pre=[0]*nextv
    def e(i,j):pre[j]|=1<<i
    for seq in chain:
        for x,y in zip(seq,seq[1:]):e(x,y)
    for d,O in zip(D,dm):
        for t in set(T)-O:e(d,t)
        for u in U:e(d,u)
    for u,O in zip(U,um):
        for t in set(T)-O:e(t,u)
    print('masks',pre)
    replay(m,pre,(dm,um),expected,flags)
case(4,[(2,{0,2}),(6,{0,1})],[(2,{3})],(6192,[4584,5292,5664,4200,5088,4512]),[(0,1),(0,2)])
case(4,[(3,{0,2}),(8,{0,1})],[(2,{0,3})],(54230,[36707,40986,45430,36465,44880,40205]),[(0,1),(0,2)])
case(5,[(2,{0,2}),(6,{0,1})],[(2,{2,4}),(6,{3,4})],(2159808,[1588944,1844304,1958880,2057664,1484448,1751232,1958880,1484448,1844304,1588944]),[(0,1),(0,2),(2,4),(3,4)])
