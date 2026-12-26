"""Exact independent cost-flag vs substring benchmark on weighted automata."""
from collections import defaultdict
from itertools import product
from math import comb
from random import Random

def triple(n):
    return tuple(product(range(n),repeat=2))

def step_plain(v,A):
    return tuple(sum(x*A[i][j] for i,x in enumerate(v)) for j in range(len(A)))

def full(u,v,word,A):
    C=u
    for c in word:C=step_plain(C,A[c])
    return sum(x*y for x,y in zip(C,v))

def matrix_score(U,V,A,w):
    d=len(U);n=len(w);H=[[-1]*d for _ in range(n+1)]
    for i,u in enumerate(U):
        if u:H[0][i]=0
    for at in range(n):
        for i,x in enumerate(H[at]):
            if x<0:continue
            R=tuple(int(j==i) for j in range(d))
            for e in range(at+1,n+1):
                R=step_plain(R,A[w[e-1]])
                for j,r in enumerate(R):
                    if r and (e==at+1 or r>=2):H[e][j]=max(H[e][j],x+int(r>=2))
    return max([x for x,v in zip(H[n],V) if v]+[-1])

def pair_score(U,V,A,w):
    d=len(U);P={i:0 for i in range(d) if U[i]};Q={}
    for c in w:
        N={};T={}
        def upd(K,x,s):K[x]=max(K.get(x,-1),s)
        for i,p in P.items():
            for j in range(d):
                if A[c][i][j]:upd(N,j,p)
        for (x,y,f),k in list(Q.items())+[((i,i,False),z) for i,z in P.items()]:
            for j,l in triple(d):
                a,b=A[c][x][j],A[c][y][l]
                if not(a and b):continue
                g=f or (x,j)!=(y,l) or min(a,b)>=2
                upd(T,(j,l,g),k)
                if j==l and g:upd(N,j,k+1)
        P,Q=N,T
    return max([z for j,z in P.items() if V[j]]+[-1])

if __name__=='__main__':
    rng=Random(5967);cases=0
    for d in range(1,5):
        for m in range(165):
            U=tuple(rng.randrange(3) for i in range(d));V=tuple(rng.randrange(3) for i in range(d))
            A=[tuple(tuple(rng.randrange(3) if rng.random()<0.65 else 0 for j in range(d)) for i in range(d)) for c in range(2)]
            W=max(1,*[x for M in A for row in M for x in row]);C=sum(U)*sum(V)
            for n in range(1,12):
                w=tuple(rng.randrange(2) for _ in range(n))
                a=pair_score(U,V,A,w);b=matrix_score(U,V,A,w);F=full(U,V,w,A);cases+=1
                assert a==b and (F==0)==(a<0)
                if F:
                    assert 2**a<=F<=C*sum(comb(n,k)*(d*d*W)**k for k in range(a+1))
    print(cases,'exact comparisons on 660 weighted automata; score, support and run-count bounds passed')
