#!/usr/bin/env python3
"""Exact independent masked-repair checks over F_101, no dependencies."""
from itertools import combinations
from collections import Counter
P=101

def rank(rows, columns):
    a=[[x%P for x in row] for row in rows]
    d=0
    for j in range(columns):
        q=next((k for k in range(d,len(a)) if a[k][j]),None)
        if q is None: continue
        a[d],a[q]=a[q],a[d]
        z=pow(a[d][j],-1,P)
        a[d]=[x*z%P for x in a[d]]
        for k in range(d+1,len(a)):
            z=a[k][j]
            if z: a[k]=[(x-z*y)%P for x,y in zip(a[k],a[d])]
        d+=1
    return d

def comps(t,edges,F):
    used=set(F); cs=[]
    for i in range(t):
        if i in used: continue
        used.add(i); todo=[i]
        for a in todo:
            for u,v in edges:
                if v==a: u,v=v,u
                if u==a and v not in used:
                    used.add(v); todo.append(v)
        cs.append(len(todo))
    return cs

def raw(t,edges,F,Y):
    X=list(range(1,t+1)); F=set(F); h=len(edges)
    w=t+h*len(Y); a=[]
    evalrow=lambda x:[pow(x,k,P) for k in range(t)]+[0]*(w-t)
    for i in F: a.append(evalrow(X[i]))
    for z,y in enumerate(Y):
        for l,(i,j) in enumerate(edges):
            if i in F or j in F:
                r=[0]*w;r[t+z*h+l]=1;a.append(r)
        for i,x in enumerate(X):
            lam=1
            for q in X:
                if q!=x: lam=lam*(y-q)*pow((x-q)%P,-1,P)%P
            r=[lam*u%P for u in evalrow(x)]
            for l,(u,v) in enumerate(edges):
                if i==u: r[t+z*h+l]=1
                if i==v: r[t+z*h+l]=-1
            a.append(r)
    m=rank(a,w); b=[0]*w;b[t-1]=1
    blur=rank(a+[b],w)>m
    # Fix transcript randomness count: remove ranks due solely to hidden masks.
    hidden_mask_rank=rank([row[t:] for row in a],w-t)
    net=m-hidden_mask_rank-len(F)
    return blur,net

def count():
    stats=Counter()
    for t in range(2,6):
        pairs=list(combinations(range(t),2))
        for code in range(1<<len(pairs)):
            E=[e for i,e in enumerate(pairs) if code>>i&1]
            # All graphs through 5, but use bounded profile mix at size 5.
            Fs=[()] + list(combinations(range(t),1))
            if t<=4: Fs+=list(combinations(range(t),2))
            for F in Fs:
                C=comps(t,E,F)
                for m in range(1,4):
                    Y=list(range(20,20+m))
                    blur,net=raw(t,E,F,Y)
                    assert blur==(max(C,default=0)>m)
                    assert net==sum(min(c,m) for c in C)
                    stats[t]+=1
    # Exact optimal output-only simulator graph for the t13/f4 fixture.
    E13={tuple(sorted((i,(i+j)%13))) for i in range(13) for j in (1,2)}
    E13|={(i,i+6) for i in range(7)}
    assert len(E13)==33
    for f in range(5):
        for F in combinations(range(13),f):
            assert comps(13,E13,F)==[13-f]
    # Actual matching/path fixtures and distinct target vulnerability to too many outputs.
    path=lambda j:[(3*j,3*j+1),(3*j+1,3*j+2)]
    specs=[(13,[(2*j,2*j+1) for j in range(5)],1,4),
           (15,sum((path(j) for j in range(5)),[]),2,4)]
    for t,E,m,f in specs:
        for F in combinations(range(t),f): assert max(comps(t,E,F))>m
        for F in (tuple(range(f)),tuple(range(t-f,t))):
            assert raw(t,E,F,list(range(20,20+m)))[0]
        fail=tuple((m+1)*j+(m-1) for j in range(f+1))
        assert not raw(t,E,fail,list(range(20,20+m)))[0]
    assert not raw(13,specs[0][1],(),[20,21])[0]
    assert raw(13,specs[0][1],(),[20,20])[0]  # repeated same locator not a new equation
    assert not raw(13,specs[0][1],(),[20,20])[1]>5+3
    print('Raw full-view F101 rank cases:',sum(stats.values()),sorted(stats.items()))
    print('Matching t13/m1/f4 and path t15/m2/f4: all deletion profiles pass.')
    print('t13/f4 simulator: 33 edges, all 1093 deletion profiles connected.')
    print('Five-node cover/fragment negative controls and duplicate-target control pass.')

if __name__=='__main__':
    count()
