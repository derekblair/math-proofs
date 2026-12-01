"""Finite arithmetic audit; no cryptographic demo or deployment."""
from fractions import Fraction as Q
from itertools import combinations, product

def all_nested(S):
    if len(S)==1:
        yield (S,)
    else:
        for tail in combinations(S,len(S)//2):
            for suffix in all_nested(tail):
                yield S,*suffix

counts=[]
for k in range(4):
    m=2**k
    count=0
    for path in all_nested(tuple(range(m))):
        count+=1
        loads=[Q(0)]*m
        offline=set()
        for t,S in enumerate(path):
            n=len(S); d=max(n//2,1)
            for i in S: loads[i]+=Q(d,n)
            discarded=set(S)-set(path[t+1]) if t+1<len(path) else set(S)
            assert len(discarded)==d and discarded.isdisjoint(offline)
            offline |= discarded
        assert len(offline)==m and max(loads)==1+Q(k,2)
    counts.append(count)
print("all nested paths with offline witness and exact online stock:",counts)
print("m=16: sessions, individual recipient wraps, holder header words: ",
      16, sum(max(n//2,1)*(n+1) for n in (16,8,4,2,1)),
      sum(max(n//2,1)*n for n in (16,8,4,2,1)))

# Check the potential argument on small finite choice instances,
# with square rational increments and a rigorous rational worst-load certificate.
a=Q(3,2)
options=((1,0,0),(0,1,0),(0,0,1),(1,1,0),(0,1,1),(1,0,1))
cases=0
for idx in product(range(1,1<<len(options)),repeat=2):
    seq=[[v for j,v in enumerate(options) if (t>>j)&1] for t in idx]
    if not any(max(map(sum,zip(v,w)))<=1 for v,w in product(*seq)): continue
    L=[0,0,0]
    for F in seq:
        x=min(F,key=lambda c:sum(r*a**l for r,l in zip(c,L)))
        L=[l+r for l,r in zip(L,x)]
    assert sum(a**l for l in L)<=2*len(L)
    cases+=1
print("exact finite potential checks:",cases)
