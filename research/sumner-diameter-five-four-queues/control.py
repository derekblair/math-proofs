#!/usr/bin/env python3
"""Literal abstract eligibility allocation and independent mask Hall check."""
from itertools import product
from functools import lru_cache

# Role order c-in,c-out,d-in,d-out. Each category has two consumers.
CAT=((0,2),(0,3),(1,2),(1,3))
def pop(S): return S.bit_count()
@lru_cache(None)
def literal(caps, d):
    if not any(d): return True
    k=next(i for i,x in enumerate(d) if x)
    D=list(d); D[k]-=1
    return any(literal(caps[:j]+(n-1,)+caps[j+1:],tuple(D))
               for j,n in enumerate(caps) if n and k in CAT[j])
checks=bad=0
for caps in product(range(5),repeat=4):
    T=sum(caps)
    pools=tuple(sum(caps[j] for j,C in enumerate(CAT) if i in C) for i in range(4))
    for d in product(range(4),repeat=4):
        if sum(d)>T or any(a>b for a,b in zip(d,pools)): continue
        fail=[]
        for S in range(1,16):
            if sum(d[i] for i in range(4) if S>>i&1)>sum(
                caps[j] for j,C in enumerate(CAT) if any(S>>i&1 for i in C)):
                fail.append(S)
        assert literal(caps,d)==(not fail)
        for S in fail:
            assert pop(S)==2 and S&3 and S&12
            C=next(j for j,p in enumerate(CAT) if all(not(S>>i&1) for i in p))
            assert caps[C]>sum(d[i] for i in CAT[C])
        checks+=1
        bad+=bool(fail)
print(f"independent literal allocation compared: {checks}; deficient pair rows: {bad}")
for r in range(1,501):
    for s in range(r+1,2*r+1):
        assert 3*s+1<=2*(r+s)+1
print("unmirrored integer rows: 125250")
