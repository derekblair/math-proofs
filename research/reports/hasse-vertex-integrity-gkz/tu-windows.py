#!/usr/bin/env python3
"""Normal-GKZ extension to certified TU systems on supplied anchor gaps."""
from importlib import import_module
from fractions import Fraction as Q
from itertools import combinations, permutations
from math import factorial
from random import Random
import sys

w=import_module("rank-windows")
r=w.r
base=w.base

def dot(x,y):return sum(a*b for a,b in zip(x,y))

def elimination(A,b=None):
    n=len(A)
    M=[list(map(Q,row))+([Q(b[i])] if b is not None else []) for i,row in enumerate(A)]
    det=Q(1)
    for i in range(n):
        j=next((j for j in range(i,n) if M[j][i]),None)
        if j is None:return (0,None)
        if j!=i:M[i],M[j]=M[j],M[i];det=-det
        a=M[i][i];det*=a
        M[i]=[x/a for x in M[i]]
        for j in range(n):
            if j!=i and M[j][i]:
                a=M[j][i]
                M[j]=[b-a*c for b,c in zip(M[j],M[i])]
    return det,None if b is None else tuple(M[i][-1] for i in range(n))

def prepare(d,R):
    windows={}
    for vec,L,U in R:
        u=tuple(vec)
        if len(u)!=d or any(a not in (-1,0,1) for a in u) or (min(u)<0 and max(u)>0):
            raise ValueError("not totally unimodular with the total row")
        if min(u)<0:u=tuple(-x for x in u);L,U=-U,-L
        if u in windows:
            l,hi=windows[u];L=max(l,L);U=min(hi,U)
        windows[u]=(L,U)
    A=tuple(set(windows)|{(1,)*d})
    for k in range(2,min(d,len(A))+1):
        for rows in combinations(A,k):
            for cols in combinations(range(d),k):
                v,_=elimination([[row[j] for j in cols] for row in rows])
                if v not in (-1,0,1):raise ValueError("non-TU minor")
    return [(u,*windows[u]) for u in sorted(windows)]

def allocate_vertex(d,D,cap,R):
    if any(L>U for _,L,U in R):return None
    rows=[(v,b) for v,L,U in R for b in {L,U}]
    for i,cap_i in enumerate(cap):
        e=tuple(int(j==i) for j in range(d))
        rows.extend(((e,0),(e,cap_i)))
    for subset in combinations(rows,d-1):
        mat=[(1,)*d]+[q for q,v in subset]
        b=[D]+[v for q,v in subset]
        det,x=elimination(mat,b)
        if not det:continue
        if all(0<=a<=B for a,B in zip(x,cap)) and all(L<=dot(u,x)<=U for u,L,U in R):
            assert all(a.denominator==1 for a in x)
            return tuple(a.numerator for a in x)
    return None

class Fiber(w.Fiber):
    def __init__(self,p,order,C,R):
        self.d=len(order)+1
        self.F=r.polynomials(p,order,C)
        self.N=sum(s*m for s,_,m in self.F)
        D=self.N
        R=[(u,max(0,L),min(D,U)) for u,L,U in R]
        self.alpha=allocate_vertex(self.d,D,[D]*self.d,R)
        if self.alpha is None:return
        self.tests=tuple(x for u,L,U in R for x in ((u,False,U),(u,True,D-L)))
        self.scale=Q((-1)**(D+self.d+len(self.tests)))
        for s,_,m in self.F:self.scale*=Q(factorial(m),factorial(s)**m)
        self.make_columns()

    def mass(self,a,u,rev):
        b=dot(a,u)
        return sum(a)-b if rev else b

def count(p,anchors,R):
    n=len(p)
    anchors=tuple(sorted(set(anchors)))
    if any(not 0<=i<n for i in anchors):raise ValueError("anchor outside input")
    p=r.closure(p)
    R=prepare(len(anchors)+1,R)
    C=base.components(base.hasse(p),sum(1<<a for a in anchors))
    Fs=[Fiber(p,z,C,R) for z in r.perm_orders(p,anchors)]
    crt=[];prod=1
    for prime in r.small_primes(n,n+1):
        crt.append((sum(F.residue(prime) for F in Fs)%prime,prime))
        prod*=prime
        if prod>factorial(n):break
    return r.crt(crt)[0]

def brute(p,h,R):
    out=0
    for perm in permutations(range(len(p))):
        if any(p[a]>>b&1 for i,a in enumerate(perm) for b in perm[i+1:]):continue
        a=[0]*(h+1);j=0
        for v in perm:
            if v<h:j+=1
            else:a[j]+=1
        if all(L<=dot(u,a)<=U for u,L,U in R):out+=1
    return out

def integral_points(d,D,B,R):
    return [a for a in r.tuples_sum(d,D) if all(x<=y for x,y in zip(a,B))
            and all(L<=dot(v,a)<=U for v,L,U in R)]

def replay():
    rng=Random(1871118)
    A=(1,0,1,0)
    B=(0,1,0,1)
    C=(1,0,0,0)
    D=(0,1,0,0)
    U=(A,B,C,D)
    samples=pos=mod=paths=0
    for _ in range(100):
        k=rng.randrange(2,7)
        Bv=[rng.randrange(5) for _ in range(4)]
        R=prepare(4,[(v,*sorted((rng.randrange(9),rng.randrange(9)))) for v in U])
        x=allocate_vertex(4,k,Bv,R)
        assert (x is not None)==bool(integral_points(4,k,Bv,R))
        samples+=1
    for s in [(1,1),(1,2),(2,2),(1,3)]:
        for it in range(30):
            p,Cs=r.make_poset(rng,3,s)
            n=len(p);t=n-3
            R=[]
            selected=[A] if it%2 else list(U[:2+rng.randrange(3)])
            for v in selected:
                opp=rng.choice((-1,1))
                u=tuple(opp*x for x in v)
                L,Ux=sorted((opp*rng.randrange(0,t+2),opp*rng.randrange(0,t+2)))
                R.append((u,L,Ux))
            actual=brute(p,3,R)
            pos+=int(actual>0)
            R=prepare(4,R)
            Fs=[Fiber(p,z,Cs,R) for z in r.perm_orders(p,(0,1,2))]
            res=[];f=1
            for prime in r.small_primes(n,n+1):
                value=0
                for F in Fs:
                    if F.alpha is not None:
                        F.path(prime);paths+=1
                    value+=F.literal(prime)
                assert value%prime==actual%prime
                res.append((value%prime,prime));f*=prime
                mod+=1
                if f>factorial(n):break
            assert r.crt(res)[0]==actual
            samples+=1
    try:prepare(3,[((1,1,0),0,2),((0,1,1),0,2),((1,0,1),0,2)])
    except ValueError:pass
    else:raise AssertionError("triangle incidence minor must have determinant 2")
    print("box and poset cases",samples,"positive posets",pos,"prime checks",mod,"normal paths",paths)

if __name__=="__main__":
    if len(sys.argv)==2:
        import json
        with open(sys.argv[1]) as f:x=json.load(f)
        print(count(x["predecessors"],x["anchors"],x["constraints"]))
    else:replay()
