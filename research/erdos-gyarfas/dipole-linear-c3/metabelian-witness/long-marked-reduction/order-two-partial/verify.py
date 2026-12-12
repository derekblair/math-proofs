"""Exact additive profile controls for the order-two translation branch."""
from itertools import combinations

def trace(w, r1=(0,1,0), wrap=(0,0,1)):
    S=[(0,0,(0,0,0))]
    for c in map(int,w):
        s,r,v=S[-1]; d=1-2*s; v=list(v)
        def add(t):
            for j,a in enumerate(t):v[j]+=d*a
        if c==1:add((1,0,0) if r==0 else r1)
        if c==2:
            if (s,r) in [(0,1),(1,0)]:add(wrap)
            r=1-r
        S.append((1-s,r,tuple(v)))
    return S

def diffs(S):
    return {tuple(x-y for x,y in zip(a[2],b[2])) for a,b in combinations(S[:-1],2) if a[:2]==b[:2]}

r=trace('1010201201012102')
assert r[0]==r[-1] and all(c==0 and max(abs(a),1)<=2 and b in (0,-1,1) and (a or b) for a,b,c in diffs(r))
for k,w in [(2,'10102102'),(-2,'10102012')]:
    r=trace(w,(k,0,0))
    assert r[0]==r[-1] and all(b==c==0 and abs(a) in (1,2) for a,b,c in diffs(r))
for k,w in [(0,'2020'),(1,'2021'),(-1,'2120')]:
    r=trace(w,(-1,0,0),(k,0,0))
    assert r[0]==r[-1] and len({u[:2] for u in r[:-1]})==4
for w,mask in [('0101012101201202',{-2,-1,0,1}),('0101012120120102',{-1,0,1,2})]:
    r=trace(w,(-1,0,0)); assert r[0]==r[-1]
    D=diffs(r);assert all(b==0 and (c!=0 or 1<=abs(a)<=3) for a,b,c in D)
    assert all((c==0 or abs(c)==1) for a,b,c in D)
    assert {-a//c for a,b,c in D if c}==mask
print('PASS: rectangle, all five small loops, and two exact C16 masks')
