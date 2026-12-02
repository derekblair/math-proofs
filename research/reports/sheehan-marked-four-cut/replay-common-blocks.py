#!/usr/bin/env python3
"""Literal local paths plus full assembled Hamilton witness validation."""
from itertools import permutations
from random import Random

def edge(x,y):return tuple(sorted((x,y)))
def edges(path):return {edge(x,y) for x,y in zip(path,path[1:])}
def cycle(path):return edges(path)|{edge(path[0],path[-1])}
def paths(n,E,a,b,M):
    rest=[x for x in range(n) if x not in (a,b)]
    for q in permutations(rest):
        v=(a,)+q+(b,)
        if M<=edges(v)<=E:yield v

RNG=Random(6041)
cases=[
    ((1,4,2,0,3),0),((1,3,0,4,2),3),((1,5,3,0,4,2),4),
    ((1,3,5,2,0,4),2),((1,3,0,5,2,6,4),5)]
parts=[]
for B,t in cases:
    n=len(B);R=tuple(range(n));H=edges(R)|edges(B)
    M={edge(t,t+1)}
    assert len(H)==2*n-2 and len({R[0],R[-1],B[0],B[-1]})==4
    assert list(paths(n,H,R[0],R[-1],M))==[R]
    Q=tuple(paths(n,H,B[0],B[-1],M))
    P=tuple(q for q in paths(n,H,R[0],R[-1],set()) if q!=R)
    assert Q and P
    parts.append((R,B,Q[0],P[0],M))

def host(V,order,offsets):
    return tuple(offsets[i]+v for i in order for v in V[i])
done=[0,0]
for k in range(2,9):
    z=list(range(k))
    for _ in range(32):
        I=[RNG.choice(parts) for j in z]
        R,B,Q,P,M=map(list,zip(*I))
        offsets=[];n=0
        for L in R:offsets.append(n);n+=len(L)
        blue=z.copy();RNG.shuffle(blue)
        r=host(R,z,offsets);b=host(B,blue,offsets)
        re,be=cycle(r),cycle(b);E=re|be
        assert not re&be
        for emptied in (None,RNG.choice(z)):
            if emptied is None:
                A=host(Q,blue,offsets);kind=0
            else:
                V=R.copy();V[emptied]=P[emptied]
                A=host(V,z,offsets);kind=1
            marks={edge(x+offsets[i],y+offsets[i]) for i in z if i!=emptied for x,y in M[i]}
            AE=cycle(A)
            assert len(A)==n and set(A)==set(range(n)) and marks<=AE<=E and AE!=re
            done[kind]+=1
assert done==[224,224]
print(*done,'verified all-marked blue-quotient and unmarked local-red witnesses')
