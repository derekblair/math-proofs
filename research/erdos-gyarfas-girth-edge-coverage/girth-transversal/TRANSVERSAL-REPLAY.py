"""Literal cubic fixture and sharp Kraft upper-bound controls."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import isqrt

def add(G,a,b):
    assert a!=b and b not in G[a]
    G[a].add(b);G[b].add(a)

def path(G,a,b,length):
    P=[a]+list(range(len(G),len(G)+length-1))+[b]
    G.extend(set() for _ in range(length-1))
    for u,v in zip(P,P[1:]):add(G,u,v)
    return P

def foster():
    G=[set() for _ in range(90)]; steps=(17,-9,37,-37,9,-17)
    for i in range(90):add(G,i,(i+1)%90)
    for i in range(90):
        j=(i+steps[i%6])%90
        if i<j:add(G,i,j)
    assert set(map(len,G))=={3}
    return G

def cycles(G,k):
    for start in range(len(G)):
        P=[start]; seen={start}
        def go(v):
            if len(P)==k:
                if start in G[v] and P[1]<P[-1]:yield tuple(P)
                return
            for w in G[v]:
                if w>start and w not in seen:
                    seen.add(w);P.append(w);yield from go(w);P.pop();seen.remove(w)
        yield from go(start)

def ge(G):
    return {(x,y) for x in range(len(G)) for y in G[x] if x<y}
def ce(C):
    return {tuple(sorted((x,y))) for x,y in zip(C,C[1:]+C[:1])}

K=foster()
assert all(not list(cycles(K,k)) for k in range(3,10))
G=[set(),set()]
common=path(G,0,1,2); r0=path(G,0,1,3); r1=path(G,0,1,3)
path(G,r0[1],r1[1],10)
stubs=[v for v,N in enumerate(G) if len(N)==2]
assert len(stubs)==12
for a,b in zip(stubs[::2],stubs[1::2]):
    z=len(G);G.extend({z+y for y in N} for N in K)
    G[z].remove(z+1);G[z+1].remove(z)
    add(G,a,z);add(G,b,z+1)
assert set(map(len,G))=={3}
C={k:list(cycles(G,k)) for k in range(3,9)}
assert {k:len(P) for k,P in C.items()}=={3:0,4:0,5:2,6:1,7:0,8:0}
H=set().union(*(ce(P) for P in C[5]))
hdeg=Counter(x for e in H for x in e)
D={x for x in hdeg if hdeg[x]==2}
turns={x:set() for x in hdeg}
for P in C[5]:
    for i,x in enumerate(P):turns[x].add(frozenset((P[i-1],P[(i+1)%5])))
flex={(x,y) for x,Y in turns.items() for y in G[x] if sum(y in T for T in Y)==2}
assert flex=={(0,common[1]),(1,common[1])}
assert len(D)==5 and common[1] in D
assert all(D.intersection(P) for P in C[5])
Ehit={min(e for e in H if x in e) for x in D}
assert all(ce(P)&Ehit for P in C[5])
assert len(D)+3*(len(G)-len(hdeg))==2*len(ge(G)-H)
print(f'CUBIC fixture |G|={len(G)} |H|={len(hdeg)} girth 5, no C8; |D|={len(D)}, flex={sorted(flex)}, {len(Ehit)} edge-transversal')
 
# Balanced two-branch forests attain the upper bound from the exact Kraft
# identity; their low girth is essential and makes them nonexamples.
def complete_two_branches(r):
    J=[set()]; layers=[[0]]; neutral=set()
    for depth in range(1,r+1):
        layer=[]
        for x in layers[-1]:
            for _ in range(2):
                y=len(J);J.append(set());add(J,x,y);layer.append(y)
        layers.append(layer)
    leaves=layers[-1]; a=leaves[:len(leaves)//2]; b=leaves[len(leaves)//2:]
    for i,x in enumerate(a):
        for y in (b[i],b[(i+1)%len(b)]):
            add(J,x,y);neutral.add((x,y))
    return J,neutral
 
for r in (2,3,4):
    J,M=complete_two_branches(r)
    assert len(M)==2**r and len(J)==2**(r+1)-1
    assert sum(Fraction(1,2**r) for _ in M)==1
    assert [v for v in range(len(J)) if len(J[v])!=3]==[0]
    g=next(k for k in range(3,2*r+2) if next(cycles(J,k),None))
    assert g<2*r+1
    print(f'KRAFT equality r={r}, neutral {len(M)}, vertices {len(J)}, girth {g} < target {2*r+1}')
