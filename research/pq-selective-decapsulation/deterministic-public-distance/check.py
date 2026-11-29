#!/usr/bin/env python3
"""Exact synthetic field fixtures, no service/API code."""
from itertools import product, combinations
from random import Random

class Field:
    def __init__(self, q, mod):
        self.q=q
        def mul(a,b):
            v=0
            while b:
                if b&1: v^=a
                a<<=1
                if a&q: a^=mod
                b>>=1
            return v
        self.m=[[mul(a,b) for b in range(q)] for a in range(q)]
        self.inv=[None]+[r.index(1) for r in self.m[1:]]
    def pows(self,a,k):
        r=[1]
        for _ in range(k-1): r.append(self.m[a][r[-1]])
        return r[:k]
    def ev(self,p,a):
        s=0
        for c in reversed(p): s=self.m[s][a]^c
        return s
    def solve(self,mat,n):
        mat=[r[:] for r in mat]; piv=[]
        for j in range(n):
            u=next((u for u in range(len(piv),len(mat)) if mat[u][j]),None)
            if u is None: continue
            i=len(piv)
            mat[i],mat[u]=mat[u],mat[i]
            mat[i]=[self.m[self.inv[mat[i][j]]][v] for v in mat[i]]
            for k,r in enumerate(mat):
                if k!=i and r[j]: mat[k]=[a^self.m[r[j]][b] for a,b in zip(r,mat[i])]
            piv.append(j)
        if any(r[-1] and not any(r[:-1]) for r in mat): return None
        out=[0]*n
        for i,j in enumerate(piv): out[j]=mat[i][-1]
        return out
    def div_monic(self,p,d):
        p=list(p); t=len(p)-len(d)+1
        result=[0]*t
        for i in range(t-1,-1,-1):
            result[i]=p[i+len(d)-1]
            for j,z in enumerate(d): p[i+j]^=self.m[result[i]][z]
        return tuple(result) if not any(p) else None

def decoder(f,x,y,b,s,t,e):
    mat=[]
    for a,r in list(zip(x,y,strict=True))+list(zip(b,s,strict=True)):
        z=f.pows(a,t+e)
        mat.append(z+[f.m[r][v] for v in z[:e]]+[f.m[r][z[e]]])
    v=f.solve(mat,t+2*e)
    if v is None: return None
    p=f.div_monic(v[:t+e],v[t+e:]+[1])
    if p is None or tuple(f.ev(p,a) for a in b)!=tuple(s): return None
    if sum(f.ev(p,a)!=r for a,r in zip(x,y,strict=True))>e: return None
    return p

def dist(a,b):
    return sum(u!=v for u,v in zip(a,b,strict=True))

def exhaustive():
    g=Field(4,7);x=(0,1,2);b=(3,);t=2;e=1
    data={p:(tuple(g.ev(p,a) for a in x),tuple(g.ev(p,a) for a in b))
          for p in product(range(g.q),repeat=t)}
    trials=0
    for s in product(range(g.q),repeat=len(b)):
        for y in product(range(g.q),repeat=len(x)):
            expected=[p for p,(r,sp) in data.items() if sp==s and dist(r,y)<=e]
            assert len(expected)<=1
            assert decoder(g,x,y,b,s,t,e)==(expected[0] if expected else None)
            trials+=1
    sub=[r for r,s in data.values() if r[0]==0]
    for p,q in combinations(sub,2):
        diff=[i for i in range(len(x)) if p[i]!=q[i]]
        mid=list(p);mid[diff[0]]=q[diff[0]]
        assert dist(p,mid)==dist(q,mid)==1
    assert len(sub)==4
    print('exhaustive GF4 transcripts',trials,'ambiguity pairs',6)

def full_geometry():
    f=Field(256,0x11b);x0=tuple(range(64));b=tuple(range(64,76));t=44;e=12
    rng=Random(430009)
    for j in range(26):
        p=tuple(rng.randrange(f.q) for _ in range(t))
        ix=set(rng.sample(x0,8));x=tuple(a for a in x0 if a not in ix)
        s=tuple(f.ev(p,a) for a in b)
        y=[f.ev(p,a) for a in x]
        for i in rng.sample(range(len(x)),j%13): y[i]^=rng.randrange(1,f.q)
        assert decoder(f,x,y,b,s,t,e)==p
    p=tuple([1]*t); x=x0[:56];s=tuple(f.ev(p,a) for a in b); y=[f.ev(p,a) for a in x]
    for i in range(13): y[i]^=i+1
    assert decoder(f,x,y,b,s,t,e) is None
    # At 13 errors, however, a wrong result is possible: construct two
    # same-sketch algebraic fixture codewords at distance exactly 25.
    roots=b+x[:31]
    p=[1]
    for a in roots:
        v=[0]*(len(p)+1)
        for i,c in enumerate(p): v[i]^=f.m[a][c];v[i+1]^=c
        p=v
    z=(0,)*t
    y1=tuple(f.ev(p,a) for a in x)
    y=[0]*len(x); y[-13:]=y1[-13:]
    assert dist(y,(0,)*len(x))==13 and dist(y,y1)==12
    assert decoder(f,x,y,b,(0,)*len(b),t,e)==tuple(p)!=z
    print('GF256 full 64/8/12 geometry: 26 positives, beyond-budget reject and sharpness controls')

if __name__=='__main__':
    exhaustive()
    full_geometry()
    assert (44+24-56)*32==384
    assert 70272+384==70656 and 70656-70627==29
    print('384 bytes; 70,656 same-base total; 29 more than fixed-fault sketch')
