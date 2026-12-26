"""Exact residue/mean obstruction for m=12 in the anisotropic rank-four case."""
from collections import Counter
from functools import lru_cache
from pathlib import Path
import sys


def dot(a,b):
    return (a&b).bit_count()&1


def fw(v):
    v=list(v)
    stride=1
    while stride<len(v):
        for x in range(len(v)):
            if not (x&stride):
                a,b=v[x],v[x|stride]
                v[x]=a+b
                v[x|stride]=a-b
        stride*=2
    return v


def templates(lines):
    for l in lines:
        if not l.startswith('candidate '):continue
        wt,e,c0,c1,c2,n=map(int,l.split()[1:])
        X=[0]+[1<<i for i in range(8)]+[c0,c1,c2]
        assert len(set(X))==12
        b=[0]*256
        for j,x in enumerate(X):
            b[x]=-1 if j>=9 and (n>>(j-9)&1) else 1
        raw=fw(b)
        h=[(t+1)%3-1 for t in raw]
        G=fw(h)
        assert sum(v!=0 for v in h)==wt and sum(x*y for x,y in zip(h,raw))==e
        c=[min(x%8,(-x)%8) for x in G]
        P=tuple(d for d in range(256) if all(c[x]==c[x^d] for x in range(256)))
        yield wt,e,h,G,P


@lru_cache(None)
def basis(S):
    B=[]
    span={0}
    for a in S:
        if a in span:continue
        B.append(a)
        span.update({x^a for x in span})
    assert set(S)==span
    return tuple(B)


def indexed_span(B):
    S=[0]
    for a in B:S += [a^x for x in S]
    return S


@lru_cache(None)
def subspaces(P):
    if len(P)<16:return ()
    if len(P)==16:return (P,)
    assert len(P)==32
    S=indexed_span(basis(P))
    return tuple(tuple(sorted(x for j,x in enumerate(S) if not dot(i,j))) for i in range(1,32))


@lru_cache(None)
def split(D):
    B=basis(D)
    seen=set()
    C=[]
    for a in range(256):
        if a in seen:continue
        c=tuple(x^a for x in D)
        C.append(c)
        seen.update(c)
    phases={}
    for p in range(256):
        k=tuple(dot(p,b) for b in B)
        if k not in phases:phases[k]=(p,tuple(1-2*dot(p,x) for x in range(256)))
    Z=tuple(z for z in range(256) if all(not dot(z,d) for d in B))
    assert len(C)==len(phases)==len(Z)==16
    return C,tuple(phases.values()),indexed_span(basis(Z))


def check(lines):
    tally=Counter()
    mean_patterns=Counter()
    for wt,e,h,G,P in templates(lines):
        tally[(wt,e,'input',len(P))]+=1
        for D in subspaces(P):
            C,phases,Z=split(D)
            for p,phase in phases:
                A=[x*y for x,y in zip(G,phase)]
                if any(any((A[k]-A[c[0]])%8 for k in c) for c in C):continue
                tally[(wt,e,'signed-phase',len(P))]+=1
                means=[]
                for c in C:
                    t=sum(A[k] for k in c)
                    assert t%16==0
                    means.append(abs(t//16))
                means.sort()
                assert means==sorted(map(abs,fw([h[p^z] for z in Z])))
                mean_patterns[(wt,e,tuple(means))]+=1
                if wt==147:
                    # w=1; the restriction has one zero and 15 signs.
                    assert any(m%2==0 for m in means)
                else:
                    # w=0; an even number of deletions flips a bent sign.
                    assert wt==150 and any(m%4!=0 for m in means)
    assert tally==Counter({
        (147,66,'input',16):180,(147,66,'signed-phase',16):180,
        (150,-36,'input',32):120,(150,-36,'signed-phase',32):3720,
        (150,0,'input',8):90,(150,72,'input',8):96,
    }),tally
    assert len(mean_patterns)==6
    for k,n in sorted(tally.items()):print(k,n)
    for k,n in sorted(mean_patterns.items()):print('absolute means',k,n)


if __name__=='__main__':
    check(Path(sys.argv[1]).read_text().splitlines())
