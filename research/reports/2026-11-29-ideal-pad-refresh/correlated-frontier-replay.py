#!/usr/bin/env python3
"""Exact finite-field rank checks of mixed independent/ramp-pad endpoints."""
from itertools import combinations,product


def rank(eqs,p=31):
    if not eqs:return 0
    A=[list(r) for r in eqs]
    t=0
    for j in range(len(A[0])):
        x=next((i for i in range(t,len(A)) if A[i][j]%p),None)
        if x is None:continue
        A[t],A[x]=A[x],A[t]
        a=A[t][j]%p
        A[t]=[(v*pow(a,-1,p))%p for v in A[t]]
        for i in range(t+1,len(A)):
            z=A[i][j]%p
            if z:A[i]=[(u-z*v)%p for u,v in zip(A[i],A[t])]
        t+=1
        if t==len(A):break
    return t


def unit(w,a):
    return tuple(int(i==a) for i in range(w))


def add(a,b):
    return tuple(x+y for x,y in zip(a,b))


def layer(n,b,t,kind,p=31):
    d=t-b;m=n-b
    if kind=='independent':
        w=n+d
        K=[[unit(w,i)] for i in range(n)]
        S=[unit(w,n+i) for i in range(d)]
        X=[tuple(pow(i,j,p) for i in range(w)) for j in range(m)]
        return w,K,S,X
    if kind=='ramp':
        w=t+d
        K=[[tuple(pow(i,j,p) for j in range(t))+(0,)*d] for i in range(n)]
        S=[unit(w,t+i) for i in range(d)]
        X=[add(S[i],unit(w,b+i)) for i in range(d)]
        return w,K,S,X
    raise AssertionError


def stack(n,b,jobs):
    blocks=[layer(n,b,t,k) for t,k in jobs]
    width=sum(q[0] for q in blocks)
    K=[[] for i in range(n)]; SS=[]; X=[]
    off=0
    for w,P,S,Y in blocks:
        def pad(r):return (0,)*off+r+(0,)*(width-off-w)
        for k,p in zip(K,P): k.extend(map(pad,p))
        SS.append(list(map(pad,S)))
        X.extend(map(pad,Y))
        off+=w
    return K,SS,X


def check(n,b,jobs):
    K,SS,X=stack(n,b,jobs)
    all_s=[u for row in SS for u in row]; all_k=[u for row in K for u in row]
    m=n-b; r=len(jobs); gam=sum(n-t for t,k in jobs if k=='ramp')
    ell=sum(t-b for t,k in jobs)
    F=max(ell,m*r-gam)
    assert rank(X)==F
    assert sum(map(rank,K))==n*r
    assert rank(all_k)==b*r+F
    Ccases=0
    for ix in combinations(range(n),b):
        C=[u for i in ix for u in K[i]]
        U=[i for i in range(n) if i not in ix]
        h=rank(C)
        x=rank(C+X)
        assert rank(C+X+all_s)-x==ell
        hrest=rank(all_k)-h
        tc=sum(rank(C+K[i])-h for i in U)-hrest
        assert tc==gam
        assert hrest==F and x-h==F
        Ccases+=1
    for (t,_),S in zip(jobs,SS):
        for ix in combinations(range(n),t):
            Y=[u for i in ix for u in K[i]]+X
            assert rank(Y+S)==rank(Y)
    return Ccases


def main():
    checks=profiles=0
    for n in range(2,8):
        for b in range(n-1):
            for a,c in combinations(range(b+1,n+1),2):
                for k in product(('independent','ramp'),repeat=2):
                    checks+=check(n,b,tuple(zip((a,c),k)))
                    profiles+=1
    print(f'{profiles} mixed threshold profiles; {checks} exact conditional entropy/correlation rank checks')


if __name__=='__main__':main()
