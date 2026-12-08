#!/usr/bin/env python3
"""Exact small checks for the doubled arc-path transfer."""
from itertools import combinations

def acyclic_max(n, arcs):
    incoming = [0] * n
    for u,v in arcs:
        incoming[v] |= 1 << u
    best = 0
    for S in range(1,1<<n):
        if S.bit_count() <= best:
            continue
        R = S
        while R:
            v = next((v for v in range(n) if R>>v&1 and not incoming[v]&R),None)
            if v is None:
                break
            R ^= 1 << v
        if not R:
            best = S.bit_count()
    return best

def graph(n, arcs, copies=2):
    N = n + copies * len(arcs)
    rows = [0] * N
    for v in range(n):
        rows[v] = 1 << v
    for i,(u,v) in enumerate(arcs):
        for j in range(copies):
            p = n + copies*i+j
            rows[u] |= 1 << p
            rows[p] = (1 << p) | (1 << v)
    return rows

def urm(rows):
    # A reached subset has an ordering in which every row sees a column
    # absent from previous rows. A topological order of the alternating
    # dependency graph gives such an ordering for every UR matching.
    cap = 1 << len(rows)
    ok = bytearray(cap)
    ok[0] = 1
    union = [0] * cap
    best = visits = 0
    for S in range(cap):
        if S:
            I = S & -S
            union[S] = union[S ^ I] | rows[I.bit_length()-1]
        if not ok[S]:
            continue
        visits += 1
        best = max(best,S.bit_count())
        for i,row in enumerate(rows):
            if row & ~union[S]:
                ok[S | (1<<i)] = 1
    return best, visits

def test():
    cases = states = 0
    for n in range(1,5):
        all_arcs = [(x,y) for x in range(n) for y in range(n) if x!=y]
        upto = len(all_arcs) if n<4 else 4
        for m in range(upto+1):
            for arcs in combinations(all_arcs,m):
                expected = 2*m + acyclic_max(n,arcs)
                actual, visits = urm(graph(n,arcs))
                assert actual == expected, (n,arcs,expected,actual)
                cases += 1
                states += visits
    bad = [(0,1),(0,3),(3,0),(1,2),(2,1)]
    assert acyclic_max(4,bad) == 2
    plain = [1<<v for v in range(4)]
    for u,v in bad:
        plain[u] |= 1 << v
    assert urm(plain)[0] == 3
    actual, visits = urm(graph(4,bad))
    assert actual == 12
    cases += 1
    states += visits
    print(f"{cases} digraphs, {states} reached row subsets; obstruction repaired")
if __name__ == "__main__":
    test()
