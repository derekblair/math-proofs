#!/usr/bin/env python3
"""Synthetic field-symbol quorum controls; no KEMs, endpoints, or real keys."""
from collections import Counter
from itertools import combinations, product
from random import Random

def value(c,x,p):
    v=0
    for a in reversed(c):v=(v*x+a)%p
    return v

def solve(M,p):
    A=[[x%p for x in row] for row in M]
    nr,nc=len(A),len(A[0])-1
    i=0;piv=[]
    for j in range(nc):
        k=next((k for k in range(i,nr) if A[k][j]),None)
        if k is None:continue
        A[i],A[k]=A[k],A[i]
        s=pow(A[i][j],-1,p)
        A[i]=[(s*x)%p for x in A[i]]
        for k in range(nr):
            if k!=i and A[k][j]:
                r=A[k][j];A[k]=[(a-r*b)%p for a,b in zip(A[k],A[i])]
        piv.append(j);i+=1
    if any(not any(row[:-1]) and row[-1] for row in A):return None
    out=[0]*nc
    for i,j in enumerate(piv):out[j]=A[i][-1]
    return out

def rs_decode(points,t,p):
    if len(points)<t:return None
    max_e=(len(points)-t)//2
    for e in (max_e,):
        rows=[]
        for x,y in points:
            xp=[pow(x,j,p) for j in range(t+e)]
            rows.append(xp+[(-y*xp[j])%p for j in range(e)]+[y*xp[e]])
        c=solve(rows,p)
        if c is None:continue
        Q=c[:t+e];E=c[t+e:]+[1];out=[0]*t
        for j in range(t-1,-1,-1):
            w=Q[e+j];out[j]=w
            for k,b in enumerate(E):Q[j+k]=(Q[j+k]-w*b)%p
        if any(Q):continue
        if sum(value(out,x,p)!=y for x,y in points)<=max_e:return tuple(out)
    return None

def robust_decode(groups,t,p,error_budget,erasure_budget):
    unavailable=sum(x is None for z in groups for x in z)
    if unavailable>erasure_budget:return None
    size=sorted(map(len,groups))
    d=len(groups)-t+1
    if 2*error_budget+erasure_budget>=sum(size[:d]):return None
    scores=[]
    for group in groups:
        c=Counter(x for x in group if x is not None)
        y,r=min(c.items(),key=lambda xy:(-xy[1],xy[0])) if c else (0,0)
        scores.append((y,max(0,2*r-sum(c.values()))))
    for threshold in sorted({0}|{b for _,b in scores if b<size[d-1]}):
        points=[(i+1,y) for i,(y,b) in enumerate(scores) if b>threshold]
        c=rs_decode(points,t,p)
        if c is None:continue
        mismatches=sum(x is not None and x!=value(c,i+1,p)
                       for i,group in enumerate(groups) for x in group)
        if mismatches<=error_budget:return c
    return None

def domains_distance(gs,t):
    D=set.union(*(set(x) for x in gs))
    return min(len(set().union(*(gs[i] for i in idx)))
               for idx in combinations(range(len(gs)),len(gs)-t+1))

def views(gs,c,p):
    n=max(set.union(*(set(x) for x in gs)))+1
    return [tuple(value(c,i+1,p) for i,g in enumerate(gs) if j in g) for j in range(n)]

def test_bad_boundary(gs,t,p,f,a):
    # Synthetic indistinguishability in the opaque symbol channel only.
    m=len(gs)
    I=min(combinations(range(m),m-t+1),key=lambda idx:len(set().union(*(gs[i] for i in idx))))
    S=set().union(*(gs[i] for i in I))
    if len(S)>2*f+a:return False
    c=[1]
    for i in range(m):
        if i not in I:
            out=[0]*(len(c)+1)
            for j,v in enumerate(c):
                out[j]=(out[j]-(i+1)*v)%p
                out[j+1]=(out[j+1]+v)%p
            c=out
    assert c[0]!=0
    X=views(gs,c,p);Y=views(gs,[0],p)
    diff=[j for j,(x,y) in enumerate(zip(X,Y)) if x!=y]
    assert set(diff)==S
    missing=set(diff[:a]);badX=set(diff[a:a+f]);badY=set(diff[a+f:])
    assert len(missing)<=a and len(badX)<=f and len(badY)<=f
    observed=[None if j in missing else Y[j] if j in badX else X[j] for j in range(len(X))]
    assert sum(o is not None and o!=x for o,x in zip(observed,X))<=f
    assert sum(o is not None and o!=y for o,y in zip(observed,Y))<=f
    return True

def self_test():
    rng=Random(141501)
    exhaustive=0
    p=5
    b=[1,2,3]
    for messages in product(range(p),repeat=2):
        clean=[value(messages,i+1,p) for i,s in enumerate(b) for _ in range(s)]
        for v in product(range(p+1),repeat=sum(b)):
            obs=[None if x==p else x for x in v]
            ee=sum(x is not None and x!=y for x,y in zip(obs,clean))
            aa=sum(x is None for x in obs)
            if 2*ee+aa>=3:continue
            blocks=[obs[:1],obs[1:3],obs[3:]]
            assert robust_decode(blocks,2,p,ee,aa)==messages
            exhaustive+=1
    random_tests=0
    p=29
    for _ in range(5000):
        m=rng.randrange(2,13);t=rng.randrange(1,m+1)
        b=[rng.randrange(1,9) for _ in range(m)]
        budget=sum(sorted(b)[:m-t+1])-1
        a=rng.randint(0,budget)
        f=(budget-a)//2
        c=tuple(rng.randrange(p) for _ in range(t))
        clean=[value(c,i+1,p) for i,s in enumerate(b) for _ in range(s)]
        bad=rng.sample(range(len(clean)),a+f)
        for j in bad[:a]:clean[j]=None
        for j in bad[a:]:clean[j]=(clean[j]+rng.randrange(1,p))%p
        groups=[];at=0
        for s in b:groups.append(clean[at:at+s]);at+=s
        assert robust_decode(groups,t,p,f,a)==c
        random_tests+=1
    cases=ambiguities=0
    p=7
    for _ in range(700):
        n=rng.randrange(2,8);m=rng.randrange(2,7);t=rng.randrange(1,min(3,m)+1)
        gs=[set(rng.sample(range(n),rng.randrange(1,n+1))) for _ in range(m)]
        dist=domains_distance(gs,t)
        Z=views(gs,[0],p)
        literal=min(sum(x!=y for x,y in zip(views(gs,c,p),Z))
                    for c in product(range(p),repeat=t) if c[0]!=0)
        assert literal==dist
        cases+=1
        for a in range(n+1):
            f=(max(0,dist-a)+1)//2
            ambiguities+=test_bad_boundary(gs,t,p,f,a)
    print(f'{exhaustive} exhaustive correctable transcripts; {random_tests} heterogeneous random decodes')
    print(f'{cases} literal overlap distances; {ambiguities} opaque-channel ambiguity witnesses')

if __name__=='__main__':
    self_test()
