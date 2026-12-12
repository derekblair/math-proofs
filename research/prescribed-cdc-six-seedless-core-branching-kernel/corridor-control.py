#!/usr/bin/env python3
from collections import Counter,defaultdict
from itertools import product
from random import Random
from seedless_control import A,B,C,L,R,tau,rooted,actual_fork,recode,linear,even,odd

# Keep the two caps identical, each with two disjoint 6-leaf children.
S=((0,1),((2,3),(4,5)))
K=(S,S)
def trunk(m):
    T=K
    for _ in range(m):T=(0,T)
    return (S,S,T)
def cuts(T,W):
    if isinstance(T,int):
        s=(W>>T)&1;return s,1-s
    a,b=map(lambda X:cuts(X,W),T)
    return min(a[0]+b[0],1+a[1]+b[1]),min(1+a[0]+b[0],a[1]+b[1])
def core(T):
    E=[]
    def go(t,path):
        if isinstance(t,int):
            c=[0]*6;c[t]=1;return c
        x=[go(v,path+(i,)) for i,v in enumerate(t)]
        E.extend((path,path+(i,),n) for i,(v,n) in enumerate(zip(t,x)) if not isinstance(v,int))
        return list(map(sum,zip(*x)))
    total=go(T,());D=Counter()
    for a,b,c in E:
        if all(0<u<v for u,v in zip(c,total)):D[a]+=1;D[b]+=1
    return D
for m in (0,1,2,32,101):
    T=trunk(m);D=core(T)
    assert sum(D.values())//2==m+5
    assert Counter(D.values())==Counter({1:4,2:m,3:2})
    assert min(min(sum(cuts(t,W)[j] for t in T) for j in range(2)) for W in range(1,63))==4

def lit(T):
    if isinstance(T,int):return {(0,1<<T)}
    return actual_fork(*map(lit,T))
P=lit(K);C0=P;seen={}
while frozenset(P) not in seen:
    assert P&C0
    seen[frozenset(P)]=len(seen)
    P=actual_fork(P,{(0,1)})
back=seen[frozenset(P)]
print("arbitrary physical robust trunk controls: 5 lengths; reduced double-star")
print("same caps all lengths admit flow: exact profile walk",len(seen),"states, repeat from",back)
