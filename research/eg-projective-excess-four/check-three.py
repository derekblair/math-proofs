#!/usr/bin/env python3
"""Exact finite claims for three heptagons / one nonagon."""
from itertools import combinations, product
def e(S,n):
    return sum((a-b)%n in (1,n-1) for a,b in combinations(S,2))
def independent(S,n):
    return e(S,n)==0
def arc8(a,b):
    return any(x+y+2==8 for u,v in zip(a,b)
               for x in (u,sum(a)-u) for y in (v,sum(b)-v))
assert max(len(s) for k in range(10) for s in combinations(range(9),k)
           if independent(s,9))==4
seats=0
for t in product("PHB",repeat=7):
    if not 1<=t.count("P")<=2 or t.count("B")>2:
        continue
    if not independent([j for j,x in enumerate(t) if x=="P"],7):
        continue
    assert any(e(U,7)==1 and sorted(t[i] for i in U) in
               (["H","H","P"],["B","P","P"])
               for U in combinations(range(7),3))
    seats+=1
assert seats>0
splits={}
for ds in ((7,7,5),(7,7,6)):
    count=0
    for r in product(*(range(1,d-2) for d in ds)):
        s=tuple(d-2-u for d,u in zip(ds,r))
        if sum(r)<7 or sum(s)<6 or max(r[:2])>3:
            continue
        if r.count(1)>1 or s.count(1)>1 or (sum(s)==6 and max(s)>3):
            continue
        count+=1
        assert arc8(r,s),(ds,r,s)
    splits[ds]=count
for n in range(4,8):
    for t in product("PHB",repeat=n):
        if t.count("H")==t.count("B")==1 and all(t[i:i+2]!=("P","P") for i in range(n-1)):
            if abs(t.index("H")-t.index("B"))==1:
                assert t in [tuple("PHBP"),tuple("PBHP")]
assert 3*(9+6//3)<45 and 3*(2+2//3)<45
assert 3*(8+4)<39 and 3*(9+8//3)<39
for k in (1,2):
    assert 3*(10-k+4*(k-1))<45-2*k
assert 3*(5+8)==45-2*3
assert 3*(10+7//3)<45
print(f"PASS {seats} chordless 7-seat words; collar splits {splits}; exact inequalities")
