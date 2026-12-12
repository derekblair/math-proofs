#!/usr/bin/env python3
from functools import lru_cache
from collections import Counter
from pump_common import F,S,C,combine,update,noK
@lru_cache(None)
def product(P,Q):return combine(P,Q)
@lru_cache(None)
def admissible(P):return noK(P)
def get(T):return (F(T),S(T),tuple(C(T,z) for z in range(1,4)))
def fork(a,b):
    f,s,c=a;g,t,d=b
    h=product(f,g)
    if not admissible(h):return None
    return h,s|t,tuple(update(x,y) for x,y in zip(c,d))
L=[get(i) for i in range(3)]
to={t:i for i,t in enumerate(L)}
edges=[]
i=0
while i<len(L):
    for j in range(i+1):
        c=fork(L[i],L[j])
        if c is None:continue
        q=to.setdefault(c,len(L))
        if q==len(L):L.append(c)
        edges.append((i,j,q))
    i+=1
cost=[1]*3+[10**30]*(len(L)-3)
W=list(range(3))+[None]*(len(L)-3)
rounds=0
while True:
    change=False;rounds+=1
    for a,b,c in edges:
        s=1+cost[a]+cost[b]
        if s<cost[c]:
            change=True;cost[c]=s;W[c]=(W[a],W[b])
    if not change:break
for i,x in enumerate(W):
    assert get(x)==L[i]
    def check_length(t):return 1 if isinstance(t,int) else 1+sum(map(check_length,t))
    assert check_length(x)==cost[i]
    def check_noK(t):return admissible(F(t)) and (isinstance(t,int) or all(map(check_noK,t)))
    assert check_noK(x)
print("exact hereditary K-free rooted states",len(L),"accepted fork transitions",len(edges))
print("states by actual support size",sorted(Counter(s.bit_count() for _,s,_ in L).items()))
print("largest minimal representative by support size",[(n,max(v for (_,s,_),v in zip(L,cost) if s.bit_count()==n)) for n in (1,2,3)])
print("minimum relaxation rounds",rounds,"full support three largest literal representative",repr(W[cost.index(max(cost))]))
