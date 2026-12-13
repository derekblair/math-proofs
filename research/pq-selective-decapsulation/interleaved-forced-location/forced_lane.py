#!/usr/bin/env python3
"""Exact synthetic checks, standard-library only; not a deployment implementation."""
from itertools import combinations, product
from fractions import Fraction
from math import comb
from random import Random

class Field:
    def __init__(self,q,poly):
        self.q=q
        def mul(x,y):
            z=0
            while y:
                if y&1: z^=x
                x<<=1
                if x&q: x^=poly
                y>>=1
            return z
        self.mul=[[mul(x,y) for y in range(q)] for x in range(q)]
        self.inv=[None]+[self.mul[x].index(1) for x in range(1,q)]
    def dot(self,a,b):
        x=0
        for u,v in zip(a,b,strict=True): x^=self.mul[u][v]
        return x
    def powers(self,x,n):
        p=[1]
        for _ in range(1,n): p.append(self.mul[p[-1]][x])
        return p[:n]
    def poly(self,roots):
        p=[1]
        for x in roots:
            r=[0]*(len(p)+1)
            for j,c in enumerate(p):
                r[j]^=self.mul[x][c]
                r[j+1]^=c
            p=r
        return p
    def rref(self,rows,n):
        a=[list(r) for r in rows]
        piv=[]
        for j in range(n):
            i=next((i for i in range(len(piv),len(a)) if a[i][j]),None)
            if i is None: continue
            k=len(piv); a[i],a[k]=a[k],a[i]
            a[k]=[self.mul[self.inv[a[k][j]]][v] for v in a[k]]
            for l in range(len(a)):
                if l!=k and a[l][j]:
                    a[l]=[u^self.mul[a[l][j]][v] for u,v in zip(a[l],a[k],strict=True)]
            piv.append(j)
        return a[:len(piv)],piv
    def kernel(self,rows,n):
        a,piv=self.rref(rows,n)
        res=[]
        for j in range(n):
            if j in piv: continue
            x=[0]*n;x[j]=1
            for i,k in enumerate(piv): x[k]=a[i][j]
            res.append(x)
        return res

def moments(f,x,z,num):
    return [f.dot([f.powers(a,num)[j] for a in x],z) for j in range(num)]

def recurrence(g, x, sent, received, erased, e, us):
    kept=[i for i in range(len(x)) if i not in erased]
    erasure_poly=g.poly(x[i] for i in erased)
    rows=[]
    for l,u in enumerate(us):
        total=len(erased)+e+u
        rs=moments(g,[x[i] for i in kept],[received[l][i] for i in kept],total)
        delta=[z^w for z,w in zip(sent[l],rs,strict=True)]
        clean=[g.dot(erasure_poly,delta[j:j+len(erasure_poly)]) for j in range(e+u)]
        rows.extend(clean[j:j+e+1] for j in range(u))
    return rows

def forced(g,x,rows,erased,e):
    basis=g.kernel(rows,e+1)
    return {i for i,a in enumerate(x) if i not in erased and
            all(g.dot(v,g.powers(a,e+1))==0 for v in basis)}

def decode(f,x,shares,t,drop):
    """Illustrate same decoder over a small synthetic share field."""
    kept=[i for i in range(len(x)) if i not in drop]
    if len(kept)<t: return None
    a,piv=f.rref([f.powers(x[i],t)+[shares[i]] for i in kept[:t]],t)
    assert len(piv)==t
    c=[r[-1] for r in a]
    return tuple(c) if all(f.dot(c,f.powers(x[i],t))==shares[i] for i in kept) else None

def fixture(f,x,erased,bad,d,us,e,independent=False):
    n=len(x);L=len(us);p=f.poly(x[i] for i in erased)
    sent=[]; recv=[]
    for l,u in enumerate(us):
        z=[(i*i+3*l+1)%f.q for i in range(n)]
        sent.append(moments(f,x,z,len(erased)+e+u))
        for j,i in enumerate(bad):
            z[i]^=f.mul[d[l][j]][f.inv[f.dot(p,f.powers(x[i],len(p)))]]
        recv.append(z)
    rows=recurrence(f,x,sent,recv,erased,e,us)
    got=forced(f,x,rows,erased,e)
    assert got<=set(bad)
    if independent:
        # Enumerate polynomial coefficients and evaluate directly using Horner.
        direct=set(range(n))-set(erased)
        def evalp(c,a):
            s=0
            for w in reversed(c): s=f.mul[s][a]^w
            return s
        nker=0
        for c in product(range(f.q),repeat=e+1):
            ev=[evalp(c,a) for a in x]
            if all(f.dot([f.mul[d[l][k]][f.powers(x[i],u)[j]] for k,i in enumerate(bad)],
                         [ev[i] for i in bad])==0 for l,u in enumerate(us) for j in range(u)):
                direct={i for i in direct if ev[i]==0};nker+=1
        assert got==direct and nker==f.q**(e+1-len(f.rref(rows,e+1)[1]))
    m=[[f.mul[d[l][k]][f.powers(x[i],u)[j]] for k,i in enumerate(bad)]
       for l,u in enumerate(us) for j in range(u)]
    assert (got==set(bad))==(len(f.rref(m,len(bad))[1])==len(bad))
    return got

def small():
    total=0
    for f,x,e,us,erasures in [(Field(4,7),range(4),2,[1,2],[()]),
                              (Field(8,11),range(4),1,[1,1],[(i,) for i in range(4)])]:
        sub=0
        for er in erasures:
            for k in range(e+1):
                for bad in combinations([i for i in range(len(x)) if i not in er],k):
                    for d in product(product(range(f.q),repeat=k),repeat=len(us)):
                        gone=fixture(f,x,er,bad,d,us,e,True)
                        c=(1,2)
                        shares=[f.dot(c,f.powers(a,2)) for a in x]
                        for j in bad: shares[j]^=1
                        result=decode(f,x,shares,2,gone|set(er))
                        assert result==(c if gone==set(bad) else None)
                        sub+=1
        total+=sub
        print('exhaustive synthetic mismatches',f.q,sub)
    return total

def paircheck():
    f=Field(4,7); pts=range(4)
    rays=[(1,)+v for v in product(range(1,4),repeat=3)]
    count=0
    for a,b in combinations(rays,2):
        for u in [1,2]:
            rows=[[f.mul[v[i]][f.powers(x,u)[j]] for i,x in enumerate(pts)] for v in [a,b] for j in range(u)]
            assert len(f.rref(rows,4)[1])>=u+1
            count+=1
    print('projective distinct-pair checks', count)

def large():
    f=Field(64,67);x=range(64);er=tuple(range(8));bad=tuple(range(8,20));us=[1]*11+[2]*11
    rand=Random(80491)
    d=[[rand.randrange(64) for _ in bad] for _ in us]
    assert fixture(f,x,er,bad,d,us,12)==set(bad)
    d=[[1]*12 for _ in us]
    assert fixture(f,x,er,bad,d,us,12)==set()
    print('64/8/12 full-rank positive and noncollision rank-two rejection controls')

def bounds():
    q=64;k=12;us=[1]*11+[2]*11
    num=sum(comb(k,h)*(q-1)**(h-1) for h in range(2,k+1))
    upper=Fraction(k,q**22)+Fraction(num,q**33)
    lower=Fraction((M:=63**11),64**32)-Fraction(comb(M,2),64**54)
    assert num==74_958_198_140_788_019_253
    assert upper*2**128<Fraction(814,1000)<1<lower*2**128
    bits=sum(8+12+u for u in us)*6
    assert bits==2838 and (bits+7)//8==355
    assert 70272+355==70627 and 70627-70293==334
    print('exact bounds, numerator, bytes, scaled upper/lower:', num,355,float(upper*2**128),float(lower*2**128))

if __name__=='__main__':
    small();paircheck();large();bounds()
