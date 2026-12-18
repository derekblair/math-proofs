"""Independent actual binary profiles and the only all-short rank exemption."""
from itertools import product
from functools import cache
from collections import Counter
from pathlib import Path
import sys
from affine_small import words,flat,basis
from atlas_transport import I,decode,key
from exception import rooted
from rank_symmetry import tag_maps

@cache
def cases(n):
    if n==1:return (0,1)
    return tuple((L,R) for k in range(1,n) for L in cases(k) for R in cases(n-k))

@cache
def signs(t):
    return {t} if isinstance(t,int) else set.union(*map(signs,t))

@cache
def P(t,h):
    if isinstance(t,int):return frozenset([t*h])
    l,r=t
    return frozenset(x^y for a in (1,2,3) if a!=h for x in P(l,a) for y in P(r,h^a))

def binary_checks():
    C=Counter()
    for n in range(1,7):
        for t in cases(n):
            Q=tuple(tuple(sorted(P(t,h))) for h in (1,2,3))
            S=signs(t)
            if S=={0}:
                assert Q==((0,),(0,),(0,))
            elif S=={1}:
                assert Q==((1,),(2,),(3,))
            else:
                immediate=(len(signs(t[0]))==len(signs(t[1]))==1)
                assert all(len(Q[h-1])>=2 for h in (1,2,3))
                assert all(((len(Q[h-1])==2)==immediate) for h in (1,2,3))
                assert all({1,2,3}-{h}<=set(Q[h-1]) for h in (1,2,3))
            C[len(Q[0])]+=1
    assert sum(C.values())==3238
    return sorted(C.items())

def exceptional_controls(previous):
    row=Path(__file__).with_name('ALL-SHORT-TYPE.row').read_text()
    G,T,L=decode(row)
    assert L.count(1)==1 and L.count(0)==16
    E=I[1]
    A=tag_maps(E)
    for f in previous:
        raw=[decode(l) for l in open(f) if l.startswith('TYPE ') and l.split()[-17:].count('2')==0]
        assert len(raw)==1
        assert key(*raw[0],A)==key(G,T,L,A)
    t=rooted(G,[(u,E[k]) for u,k in T],L)
    X=flat(t)
    groups=[[i for i,e in enumerate(X) if v in e] for v in [0,1]]
    O=[i for i,(u,v) in enumerate(X) if u>=2]
    for g in groups:assert len(g)==2
    assert len(O)==6
    count=[0,0,0]
    sample=[(2,3,2,2,1,3,3,2,1,2),(2,3,3,3,1,3,3,2,1,2)]
    A=[[False,False],[False,False]]
    for W in words(t,1):
        b=[((W[i]<<(2*(X[i][0]-2)))^(W[i]<<(2*(X[i][1]-2))))&63 for i in O]
        V=[len(basis(b))==6 and W[x]!=W[y] for x,y in groups]
        if W in sample:A[sample.index(W)]=V
        for j in range(2):count[j]+=V[j]
        count[2]+=all(V)
    assert A==[[True,False],[False,True]]
    assert count==[48,48,0]
    return count

if __name__=='__main__':
    print('3238 literal binary rooted models verify the size-two iff mono-opposite condition:',binary_checks())
    print('all-short stem-one ordinary-rank8 choices for group0, group1, both:',exceptional_controls(sys.argv[1:]))
