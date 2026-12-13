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
    assert len(intersections) == len(edge_set)
    cover = next(k for k in range(m+1) if any(
        all(set(s)&edge for edge in flags) for s in combinations(T,k)))
    assert cover == len(edge_set)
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

if __name__ == "__main__":
    replay(4, [0,112,496,496,0,16,32,64,128,503,1015],
           ([{0}]*3+[{0,1}]*2,[{3}]*2),
           (154,[104,126,136,111,127,109]), [(0,1)])
    replay(5, [0,224,992,992,992,0,32,64,128,256,999,2023,3055,5103,9199],
           ([{0}]*3+[{0,1}]*2,[{3,4}]*2+[{4}]*3),
           (1374,[918,1104,1200,1254,969,1119,1200,969,1104,918]), [(0,1),(3,4)])
