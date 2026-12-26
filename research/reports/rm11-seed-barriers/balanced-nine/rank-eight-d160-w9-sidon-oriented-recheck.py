#!/usr/bin/env python3
"""Independently validate each exported survivor by direct original lifts."""
import itertools, json, sys

A = [0,1,2,4,8,16,32,64,57,86,115,124]
a = [sum((d & x).bit_count() % 2 for x in A) for d in range(128)]
cuts = [d for d in range(1, 128) if a[d] in (3, 9)]
def span(xs):
    S = {0}
    for x in xs:
        S |= {x ^ y for y in S}
    return S
def xor(xs):
    z = 0
    for x in xs: z ^= x
    return z
subs = list(itertools.combinations(range(9), 2)) + list(itertools.combinations(range(9), 4))
N = args = 0
seen = set()
for line in open(sys.argv[1]):
    r = json.loads(line)
    P, rows = r['projected'], r['rows']
    assert len(set(P)) == 9 and xor(P[:4]) == 0
    assert len(span(x ^ P[0] for x in P)) == 128
    key = tuple(P[:4] + sorted(P[4:]))
    assert key not in seen
    seen.add(key)
    by = {d: [] for d in cuts}
    for S in subs:
        d = xor(P[i] for i in S)
        if d in by: by[d].append(sum(1 << i for i in S))
    accepted = 0
    for t in range(512):
        expected = all((mask&t).bit_count()%2 == rhs for mask,rhs in rows)
        direct = (t&15).bit_count()%2 == 1 and all(
            any((t&s).bit_count()%2 == (a[d]==3) for s in by[d]) for d in cuts)
        assert expected == direct, (P,t)
        accepted += direct
    assert accepted > 0
    args += accepted
    N += 1
assert N == 97
print('survivors', N, 'direct lift labelings tested', 512*N, 'feasible labelings', args)
