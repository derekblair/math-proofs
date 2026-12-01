#!/usr/bin/env python3
"""Pure finite cases for excess four and independent heptagons."""
from itertools import combinations

def circ(n):
    return {tuple(sorted((i, (i+1) % n))) for i in range(n)}

def cross(a,b):
    return len(set(a+b))==4 and ((a[0]<b[0]<a[1]) != (a[0]<b[1]<a[1]))

E=circ(7)
X=tuple(sorted(set(combinations(range(7),2))-E))
allowed=[]
for mask in range(1<<len(X)):
    chords={c for j,c in enumerate(X) if mask>>j&1}
    if all(set(a)&set(b) or cross(a,b) for a,b in combinations(chords,2)):
        allowed.append(E|chords)
assert len(allowed)==1136
tested=0
for P in [(0,), *[(0,q) for q in range(2,6)]]:
    H=set(range(7))-set(P)
    triples=[list(combinations(sorted((*hh,p)),2))
             for p in P for hh in combinations(H,2)]
    for G in allowed:
        if any(e in G for e in combinations(P,2)):
            continue
        if any(sum(p in edge for edge in G)>4 for p in P):
            continue
        tested+=1
        assert any(sum(edge in G for edge in tt)==1 for tt in triples),(P,G)
assert tested>0

# The four triples of five consecutive H seats force a crossing
# pair if no induced triangle-and-leaf face patch occurs.
E6=circ(6)
X5=tuple(sorted(set(combinations(range(5),2))-E6))
n=0
for mask in range(1<<len(X5)):
    chords={c for j,c in enumerate(X5) if mask>>j&1}
    if any(sum(q in (E6|chords) for q in combinations(T,2))==1
           for T in combinations(range(5),3)):
        continue
    n+=1
    assert any(cross(a,b) for a,b in combinations(chords,2))
assert n>0

# If all common-edge triangles in the K4 exceptional case
# were facial, three distinct B seats would be flanked by
# both of two H seats.
for hs in combinations(range(7),2):
    flank=[x for x in range(7) if all(tuple(sorted((x,h))) in E for h in hs)]
    assert len(flank)<3
assert 16>2*8-2 # K4,4 
assert 10+5+5-4==10+6+6-6==9+5+6-4==9+7+6-6==16
assert 3*(9+7//3)<48
assert 3*(12+9//3)<50
assert 3*(10+7//3)<40
assert 3*(8+4)<42 and 3*9<42
assert all(3*(9+3*k)<46 for k in range(3))
print(f'PASS {len(allowed)} essential chord supports, {tested} colored cases, '
      f'{n} crossing survivors, and exact defect inequalities')
