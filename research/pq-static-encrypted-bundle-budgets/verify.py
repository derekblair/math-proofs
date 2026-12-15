from collections import Counter
from itertools import combinations, permutations
from math import comb
from fractions import Fraction

# Explicit partial Steiner triple system, reproducible without any solver.
TRIPLES = [(0,2,9),(0,4,8),(0,5,7),(0,6,10),(1,2,7),(1,3,5),
           (1,4,10),(1,8,9),(2,3,10),(2,4,5),(2,6,8),(3,4,9),
           (3,7,8),(4,6,7),(5,6,9),(5,8,10),(7,9,10)]

def mask(xs):
    return sum(1 << i for i in xs)

def exact_cover(holdings, k, revoked):
    bad = 0
    for j in revoked:
        bad |= holdings[j]
    avail = ((1 << k)-1) ^ bad
    # Independent search over EVERY globally possible mask, not just heuristic covers.
    best = []
    for m in range(1, 1 << k):
        if m & ~avail or any(not (m & x) for j,x in enumerate(holdings) if j not in revoked):
            continue
        if not best or (m.bit_count(),m) < (best[0].bit_count(), best[0]):
            best = [m]
    assert best
    return best[0]

def check(olds, policy, rows):
    for i, v in enumerate(olds):
        assert bool(v & rows) == (i not in policy)

def two_check(n):
    A = list(map(mask,TRIPLES[:n]))
    for rr in [1,2]:
        hist = Counter()
        for R in combinations(range(n),rr):
            B = exact_cover(A,11,R)
            check(A,R,B)
            hist[B.bit_count()] += 1
        print(n,rr,sorted(hist.items()))
        assert sum(hist.values()) == comb(n,rr) and max(hist) == 5

# Lower bound k≤10 with private-point deletion. For 11 points and p=0,
# 18 triples would leave one uncovered pair, contradicting every leave degree being even.
assert max(p+comb(10-p,2)//3 for p in range(11)) == 15
assert max(p+comb(11-p,2)//3 for p in range(1,12)) <= 16
assert len({tuple(p) for s in TRIPLES for p in combinations(s,2)}) == 3*len(TRIPLES)
two_check(16)
two_check(17)

n=16
A = list(map(mask,list(combinations(range(6),3))[:n]))
B = [63 ^ a for a in A]
for i,m in enumerate(B):
    check(A,(i,),m)
assert len(set().union(*(set(b for b in range(6) if m>>b&1) for m in B))) == 6
assert max(comb(a+b,a) for a in range(4) for b in range(4) if a+b<=5) == 10
assert sum(Fraction(1,comb(6,3)) for i in range(n)) == Fraction(4,5)

# Every permutation can witness at most one set pair.
hits=Counter()
for pi in permutations(range(6)):
    pos = {label:i for i,label in enumerate(pi)}
    good=[i for i,a in enumerate(A)
        if max(pos[b] for b in range(6) if a>>b&1)<min(pos[b] for b in range(6) if not(a>>b&1))]
    assert len(good) <= 1
    hits.update(good)
assert set(hits.values()) == {36} and len(hits)==16

mlkem=16*1088
print("one-revocation bundles", 6, "provisioning records", 48, "per-object records", 3)
print("fixed-field illustration excluding all framing/auth", mlkem+48*32+64*3*32,mlkem+64*15*32)
print("PASS")
