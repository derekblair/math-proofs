#!/usr/bin/env python3
from functools import lru_cache
from itertools import combinations
from collections import Counter

@lru_cache(None)
def f(t):
    if isinstance(t,int):return frozenset({(0,1<<t)})
    return fork(f(t[0]),f(t[1]))
def fork(a,b):
    c={(v^w,p^q^w) for p,v in a for q,w in b}
    return frozenset(c|{(p,v^p) for p,v in c})
def supp(x):
    a=0
    for p,v in x:a|=p|v
    return a
def period(x):
    return any(all((p^d,v) in x and (p,v^d) in x for p,v in x)
        for d in [3,5,6])
def boundary(m,s):
    return [sum(((m>>i)^(m>>(i^(1<<j))))&1 for i in range(1<<s) if not i>>j&1) for j in range(s)]
for s in (2,3,4):
    k=0
    for m in range(1,(1<<(1<<s))-1):
        e=boundary(m,s);assert sum(e)>=s
        if e==[1]*s:
            assert m.bit_count() in [1,(1<<s)-1]
            k+=1
    assert k==2*(1<<s)
    print("cube dimension",s,"unit-boundary subsets",k)

x=f(((0,1),(0,2)));y=f((((0,1),(0,2)),0))
assert (len(x),len(y),supp(x),period(x),period(y))==(7,8,7,False,False)
P=[f(i) for i in range(3)];seen=set(P);n=Counter()
i=0
while i<len(P):
    s=P[i]
    for q in P[:i+1]:
        c=fork(s,q)
        if period(c):continue
        for a,b in [(s,q),(q,s)]:
            if supp(b).bit_count()>1:
                assert len(c)-len(a)>=2
                n[len(c)-len(a)]+=1
        if c not in seen:
            seen.add(c);P.append(c)
    i+=1
print("mono literal width",len(x),len(y),"independent rooted states",len(P),"accepted nonmono growth histogram",sorted(n.items()))
