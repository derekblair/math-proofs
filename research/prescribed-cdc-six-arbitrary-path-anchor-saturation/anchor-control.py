#!/usr/bin/env python3
from itertools import product
from random import Random

def L(w): p,v=w; return v,p
def R(w): p,v=w; return v,p^v
def tau(w): p,v=w; return p,p^v
def plus(a,b): return a[0]^b[0],a[1]^b[1]
def flip(P):return P|{tau(q) for q in P}
def fork(P,Q):return flip({plus(L(p),R(q)) for p,q in product(P,Q)})
def add(A,B):return {a^b for a,b in product(A,B)}
def twig(e):
    x,y=(1<<i for i in e)
    return {(x^y,x),(x^y,y)}
def tree(seq):
    d=[1]*6
    for i in seq:d[i]+=1
    E=[]
    for j in seq:
        i=d.index(1)
        E.append((i,j));d[i]-=1;d[j]-=1
    E.append(tuple(i for i,a in enumerate(d) if a==1))
    return E

even={i for i in range(64) if i.bit_count()%2==0}
odd=set(range(64))-even
whole=set(product(even,odd))
choices=list(product(range(6),repeat=4))
r=Random(7614502)
checked=0
for seq in choices:
    E=tree(seq)
    A={0}
    for e in E:A=add(A,{1<<i for i in e})
    assert A==odd
    checked+=1
for j in r.sample(choices,128):
    E=tree(j);r.shuffle(E)
    for H in (True,False):
        if H:P=flip({(p,1) for p in even})
        else:P=flip({(0,v) for v in odd})
        A={1 if H else 0}
        for e in E:
            Q=twig(e)
            A=add(A,{v for p,v in Q})
            H=not H
            P=fork(P,Q)
            covered=set(product(even,A) if H else product(A,odd))
            assert covered<=P and P<=whole
        assert P==whole
# Disconnected off-path graph never fills the guaranteed anchor set,
# even after many repeated branches. No full graph noflow claimed.
A={0};E=[(0,1),(1,2),(3,4),(4,5)]*5
for e in E:A=add(A,{1<<i for i in e})
assert len(A)==16
print("exact spanning-tree anchor checks",checked)
print("full profile products",256,"with",128*2*5,"individual six-mark forks")
print("disconnected 20-step negative for the guarantee: only",len(A),"anchor words")
