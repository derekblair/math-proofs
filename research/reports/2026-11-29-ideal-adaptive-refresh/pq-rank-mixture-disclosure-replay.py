#!/usr/bin/env python3
"""Exact synthetic checks of rank-capped refresh. No real devices or protocols."""
from fractions import Fraction as F
from itertools import product,combinations
from functools import lru_cache

@lru_cache(None)
def compositions(m,l):
    if l==1:return [(m,)]
    return [(k,)+r for k in range(m+1) for r in compositions(m-k,l-1)]

def g(t,n):
    return min(F(n),F(t*t,n)) if n else F(0)

def formula(m,t,l):
    if m<=l*t:return F(1)
    n=m-(l-1)*t
    return F((l-1)*t,m)+F(t*t,n*m)

countpart=0
for m,t,l in product(range(1,18),range(1,11),range(1,6)):
    assert max(sum(g(t,n) for n in C)/m for C in compositions(m,l))==formula(m,t,l)
    countpart+=len(compositions(m,l))

def gfprod(a,b,bits,poly):
    z=0
    while b:
        if b&1:z^=a
        b>>=1;a<<=1
        if a>>bits:a^=poly
    return z

def coeffs(f,r,t):
    return [(f>>(r*k))&((1<<r)-1) for k in range(t+1)]

def evalf(f,x,r,t,poly):
    cs=coeffs(f,r,t)
    if x==1<<r:return cs[-1]
    v=0
    for c in reversed(cs):v=gfprod(x,v,r,poly)^c
    return v

wcount=fcount=sidecount=0
for r,fieldpoly in [(1,0b11),(2,0b111),(3,0b1011)]:
  for d in range(r+1,10):
    t=(d-1)//r
    m=min((1<<r)+1,t+4)
    for pts in [range(m),list(range(m-1))+[(1<<r)]]:
      ev=[[evalf(f,x,r,t,fieldpoly) for x in pts] for f in range(1<<d)]
      memberships=[tuple(j for j,a in enumerate(row) if a==0) for row in ev[1:]]
      for j,x in enumerate(pts):
        # Enumerate all pads in the linear image of the transpose evaluation map.
        # Sampling each dual-field coordinate equally emits uniform on its image.
        basis=[evalf(1<<i,x,r,t,fieldpoly) for i in range(d)]
        pads=[sum((((a&c).bit_count()&1)<<i) for i,c in enumerate(basis))
              for a in range(1<<r)]
        for f,row in enumerate(ev):
            W=sum((-1)**((f&p).bit_count()&1) for p in pads)
            assert W==((1<<r) if row[j]==0 else 0)
            fcount+=1
      for weights in [tuple(1 for j in pts),tuple(j+1 for j,_ in enumerate(pts)),
                       tuple((j*j+2*j)%7 for j,_ in enumerate(pts))]:
        z=sum(weights)
        assert max(sum(weights[i] for i in A) for A in memberships)==sum(sorted(weights,reverse=True)[:t])
        wcount+=1
      if m<=6:
        for l in range(1,4):
            worst=F(0)
            for labels in product(range(l),repeat=m):
                second=F(0)
                for c in range(l):
                    n=labels.count(c)
                    if not n:continue
                    hit=max(sum(labels[i]==c for i in A) for A in memberships)
                    assert hit==min(t,n)
                    second+=F(hit*hit,n*m)
                worst=max(worst,second);sidecount+=1
            assert worst==formula(m,t,l)

def prem(p,m):
    while p.bit_length()>=m.bit_length():
        p^=m<<(p.bit_length()-m.bit_length())
    return p

mods=(0b10,0b11,0b111,0b1011,0b1101) # distinct monic irreducibles over F2
ranks=[x.bit_length()-1 for x in mods]
rvar=0
for d in range(3,11):
    masks=[{j for j,m in enumerate(mods) if prem(a,m)==0} for a in range(1,1<<d)]
    for w in product(range(3),repeat=len(mods)):
        got=max(sum(w[j] for j in A) for A in masks)
        exp=max(sum(w[j] for j in I) for n in range(len(mods)+1)
                for I in combinations(range(len(mods)),n) if sum(ranks[j] for j in I)<d)
        assert got==exp
        rvar+=1

# Exact resource comparisons from a specified sufficient CQ spectral envelope.
K=100*15*8759*2**256
assert K*9<2**284 and K*9>=2**282  # r=j=142, t=3; j=141 fails with t=3.
assert K>=2**279 and K<2**280-1
assert K*(2**233-1)>=2**512-1 # rank≤279 fails under possible binary selector label.
best=(10**9,None)
for r in range(1,512):
    for j in range(r+1): # evaluation subset with fixed uniform orientation bits
        t=511//r
        if K*t*t<2**(2*j) and r+j<best[0]:best=(r+j,(r,j,t))
assert best==(284,(142,142,3))
assert K*(2**373-1)**2>=(2**512-1)**2 # hidden selector: rank≤139 fails even without label.
# Only r=140,j=142 can have cost≤282 after the weighted Singleton bound.
for r in range(140,512):
    for j in range(max(0,283-r)):
        if r+j<=282 and K*(511//r)**2<2**(2*j):assert (r,j)==(140,142)
m=2**142
ratio=F(2**232-1,2**372-1)
assert 1+(m-1)*ratio>4 and K*25>=m*m  # second moment rules out r140,j142.

print("partition shapes",countpart,"field stationarity coefficients",fcount,
      "arbitrary weight evaluations",wcount,"side-label maps",sidecount,
      "heterogeneous knapsack comparisons",rvar,"binary sizing exact")

