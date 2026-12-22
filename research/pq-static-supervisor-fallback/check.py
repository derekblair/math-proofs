#!/usr/bin/env python3
"""Exact access structure checks in the finite-field linear schemes."""
from itertools import product
M=17

def rank(A,n):
    A=[list(R) for R in A]; d=0
    for j in range(n):
        k=next((i for i in range(d,len(A)) if A[i][j]%M),None)
        if k is None:continue
        A[k],A[d]=A[d],A[k]
        z=pow(A[d][j]%M,-1,M)
        A[d]=[v*z%M for v in A[d]]
        for i in range(d+1,len(A)):
            z=A[i][j]
            if z:A[i]=[(a-z*b)%M for a,b in zip(A[i],A[d])]
        d+=1
    return d

def key_matrix(p,q,N,c,C,scheme):
    # Vectors describe the dealer's scalar operands, K at index 0.
    k=1
    def col():
        nonlocal k
        k+=1
        return {k-1:1}
    def lin(*z):
        R={}
        for a,s in z:
            for i,aa in a.items():R[i]=(R.get(i,0)+s*aa)%M
        return R
    K={0:1}; U=col()
    def poly(root,t):
        return [root]+[col() for _ in range(t-1)]
    def at(P,x):
        return lin(*((a,pow(x,j,M)) for j,a in enumerate(P)))
    if scheme=='thin-pq':
        R=poly(lin((K,1),(U,-1)),q)
        Q=[[at(R,x)] for x in range(1,N+1)]
        CT=[U]+[at(R,x) for x in range(N+1,N+(q-p)+1)]
        S=U
    else:
        V=col()
        P=poly(lin((K,1),(U,-1)),p)
        R=poly(lin((K,1),(V,-1)),q)
        Q=[[at(P,x),at(R,x)] for x in range(1,N+1)]
        CT=[U]
        S=V
    Cpolys=[poly(z,c) for z in CT]
    Q.extend([[at(P,x) for P in Cpolys] for x in range(1,C+1)])
    Q.append([S])
    return [[[a.get(i,0) for i in range(k)] for a in player] for player in Q],k

def check(p,q,N,c,C,kind):
    A,k=key_matrix(p,q,N,c,C,kind)
    pm=(1<<N)-1;cm=(1<<C)-1;unit=[1]+[0]*(k-1);tests=0
    stats=[0,0]
    for z in range(1<<len(A)):
        a=(z&pm).bit_count(); b=((z>>N)&cm).bit_count(); sup=z>>(N+C)
        desired= (a>=p and b>=c) or (a>=q and sup==1)
        G=[r for i,x in enumerate(A) if z>>i&1 for r in x]
        growth=rank(G+[unit],k)-rank(G,k)
        assert growth==int(not desired)
        stats[int(desired)]+=1;tests+=1
    for packet in A:assert rank(packet,k)==len(packet)
    return tests,stats

if __name__=='__main__':
    configs=[(1,2,3,1,1),(1,3,4,2,3),(2,3,4,2,3),(2,5,6,3,4),(3,5,6,1,3)]
    total=0
    for tup in configs:
        for scheme in ('thin-pq','dual-track'):
            t,v=check(*tup,scheme)
            total+=t
            print(tup,scheme,t,v)
    print('All exact coalition tests, both access endpoints:',total)
    N,C,H,B,g=64,2,1104,32,1
    cost=lambda a,b:(N+C+1)*H+B*(N*a+C*b+1)
    assert (cost(1,g+1),cost(2,1),cost(2,1)-cost(1,g+1))==(76176,78160,1984)
