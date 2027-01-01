#!/usr/bin/env python3
"""Exact zero-weight saturation of a nonnegative fixed integer configuration."""
from fractions import Fraction as Q
from importlib import import_module
from itertools import combinations, product, count
from math import factorial
from collections import deque
tu=import_module("tu-windows")
g=import_module("moments")


def frac(x):return x-(x.numerator//x.denominator)
def mod_lattice(x,y):return tuple(frac(a+b) for a,b in zip(x,y))

class Saturate:
    def __init__(self,A):
        self.A=tuple(tuple(a) for a in A)
        A=self.A
        if not self.A or any(len(a)!=len(self.A[0]) or min(a)<0 or not any(a) for a in A):
            raise ValueError("nonempty nonnegative nonzero columns required")
        cols=range(len(A));rows=range(len(A[0]))
        for d in range(min(len(rows),len(cols)),0,-1):
            found=False
            for rs in combinations(rows,d):
                for cs in combinations(cols,d):
                    B=tuple(tuple(A[j][i] for j in cs) for i in rs)
                    t,_=tu.elimination(B)
                    if t:
                        self.rs=rs;self.cs=cs;self.B=B
                        found=True
                        break
                if found:break
            if found:break
        self.d=d
        self.proj=tuple(tuple(a[i] for i in self.rs) for a in A)
        self.bases=[]
        for cs in combinations(cols,d):
            B=tuple(tuple(self.proj[j][i] for j in cs) for i in range(d))
            t,_=tu.elimination(B)
            if t:self.bases.append((cs,B))
        self.zero=(Q(0),)*d
        C=tuple(self.sig(a) for a in self.proj)
        self.residues={self.zero}
        q=deque([self.zero])
        while q:
            a=q.popleft()
            for b in C:
                c=mod_lattice(a,b)
                if c not in self.residues:self.residues.add(c);q.append(c)
        self.sat=list(self.proj)
        upper=tuple(sum(a[i] for a in self.proj) for i in range(d))
        for b in product(*(range(u+1) for u in upper)):
            if not any(b) or b in self.sat or self.sig(b) not in self.residues:continue
            if self.conic(b) is not None:self.sat.append(b)
        self.sat=tuple(self.sat)
        self.k={u:j for j,u in enumerate(self.sat)}

    def coords(self,b):
        return tu.elimination(self.B,b)[1]

    def sig(self,b):
        return tuple(frac(x) for x in self.coords(b))

    def conic(self,b):
        for j,M in self.bases:
            z=tu.elimination(M,b)[1]
            if min(z)>=0:return j,z

    def path(self,b):
        y=tuple(b[i] for i in self.rs)
        # Exact real-span check before discarding dependent rows.
        coords=self.coords(y)
        if any(sum(self.A[j][i]*c for j,c in zip(self.cs,coords))!=b[i]
               for i in range(len(b))):
            return None
        if self.sig(y) not in self.residues:return None
        choice=self.conic(y)
        if choice is None:return None
        J,Z=choice
        C=tuple(a.numerator//a.denominator for a in Z)
        rem=tuple(v-sum(self.proj[j][i]*m for j,m in zip(J,C))
                  for i,v in enumerate(y))
        path=[j for j,n in zip(J,C) for _ in range(n)]
        if any(rem):
            assert rem in self.k
            path.append(self.k[rem])
        assert all(sum(self.sat[j][i] for j in path)==a for i,a in enumerate(y))
        return path,y

    def eval(self,b,W):
        B=self.path(b)
        if B is None:return Q(0)
        P,target=B
        x=list(W)+[0]*(len(self.sat)-len(W))
        return evaluate_degree(self.sat,P,x,sum(target))


def evaluate_degree(A,path,weights,total):
    if not path:return Q(1)
    for d in count(1):
        T=g.Transport(A,d)
        try:
            return T.at(path,weights)
        except g.Unforced:
            pass
        H=len(T.vars)
        e=[(H+1)**i for i in range(len(A))]
        want=total*e[-1]+1
        trial=want+len(path)*H*e[-1]
        V=[]
        for t in range(1,trial+1):
            try:
                V.append((t,T.at(path,[a+t**f for a,f in zip(weights,e)])))
            except g.Unforced:continue
            if len(V)==want:return g.at_zero(V)


def literal(A,b,x):
    def f(i,c):
        if i==len(A):return Q(not any(c))
        a=A[i]
        kmax=min(v//w for v,w in zip(c,a) if w)
        return sum(Q(x[i]**k,factorial(k))*f(i+1,tuple(v-k*w for v,w in zip(c,a)))
                   for k in range(kmax+1))
    return f(0,b)


def replay():
    allx=[((2,),(3,)),((4,),(6,)),((1,0),(1,2),(1,3)),
          ((2,0),(0,2),(1,1)),((2,4),(3,6))]
    cases=forced=holes=0
    for A in allx:
        N=Saturate(A)
        for b in product(range(5),repeat=len(A[0])):
            W=tuple(((i+2)%4) for i in range(len(A)))
            v=literal(A,b,W)
            P=N.path(b)
            if P is None:
                assert v==0
                cases+=1
                continue
            path,y=P
            u=W+(0,)*(len(N.sat)-len(W))
            assert literal(N.sat,y,u)==v
            if not v and any(j>=len(A) for j in path):holes+=1
            if len(A[0])==1:
                for D in (1,2):
                    try:z=g.Transport(N.sat,D).at(path,u)
                    except g.Unforced:continue
                    assert z==v
                    forced+=1
                    break
            cases+=1
    assert forced>2 and holes>0
    print("saturation",len(allx),"configurations",cases,"literal checks",holes,"zero-weight holes",forced,"transport checks")

if __name__=="__main__":replay()
