#!/usr/bin/env python3
"""Finite exact-feasibility scout, using MILP only to propose candidate patches."""
import argparse
from collections import defaultdict
from bisect import bisect_right
from phase_exact import build, classes
from math import gcd
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint
from scipy.sparse import coo_matrix

class Model:
    def __init__(self):
        self.cost=[]; self.ri=[]; self.ci=[]; self.v=[]; self.lo=[]; self.hi=[]
    def var(self,c=0):
        self.cost.append(c);return len(self.cost)-1
    def row(self,pairs,lo,hi=None):
        for i,v in pairs:
            self.ri.append(len(self.lo));self.ci.append(i);self.v.append(v)
        self.lo.append(lo);self.hi.append(lo if hi is None else hi)
    def solve(self,t):
        shape=(len(self.lo),len(self.cost))
        A=coo_matrix((self.v,(self.ri,self.ci)),shape=shape).tocsr()
        return milp(self.cost,integrality=np.ones(shape[1]),bounds=Bounds(0,1),
                    constraints=LinearConstraint(A,self.lo,self.hi),
                    options={"time_limit":t})

def model(a0,b,mult,window):
    M=Model()
    vals=[a0+2*b*t for t in range(mult)]
    allowed=[(i,j) for i in range(-window,window+1) for j in range(-3,b+4)]
    def row_cell(a,d):
        k=(-a*pow(b,-1,a*a+b*b))%(a*a+b*b)
        return (d[0]+d[1]*k)%(a*a+b*b)>=a*a+b*b-a
    S={d:M.var(1) for d in allowed if all(not row_cell(a,d) and not row_cell(a,(d[0],d[1]+1)) for a in vals)}
    T={d:M.var() for d in allowed if all(not row_cell(a,d) for a in vals)}
    M.row([(x,1) for x in T.values()],2)
    Metas=[]
    for a in vals:
        n=a*a+b*b;k=(-a*pow(b,-1,n))%n
        P=lambda d:(d[0]+d[1]*k+1)%n
        D=defaultdict(list);E=defaultdict(list)
        for (i,j),e in S.items():
            D[P((i,j))].append(e)
            D[P((i,j+1))].append(e)
        for d,e in T.items():E[P(d)].append(e)
        for u in set(D)|set(E):
            M.row([(s,1) for s in D[u]+E[u]],0,1)
        R=set(range(n-a+1,n))|{0}
        queries=[]
        for side in range(2):
            pos=lambda x:(-x*k%n) if side else x
            unpos=lambda t:(t*k%n) if side else t
            tests=[]
            if not side and a>=3*b:
                tests=[(P((-a//2,j)),P((-a//2,j+1))) for j in range(b,3*b,2)]
                x = -a//2
                tests.append((P((x,1)),P((x-b,a-1))))
            A=set(map(pos, R|set(D)|set(E)))
            for p,q in tests:A.add(p);A.add(q)
            A=sorted(A)
            z={t:M.var() for t in A}
            queries.append((A,z))
            for p,q in tests:M.row([(z[p],1),(z[q],1)],1)
            for t,prev in zip(A,[A[-1]]+A[:-1]):
                j=unpos(t);c=(t-prev-1)%n %2
                v=[(z[t],1),(z[prev],-1 if c else 1)]
                v.extend((x,-1) for x in D[j])
                if not side:v.extend((x,1) for x in E[j])
                M.row(v,(2 if j in R else 1)-c)
        Metas.append((a,n,k,D,R,queries))
    return M,S,T,Metas

def add_cuts(M, part, meta):
    a,n,k,D,R,maps=meta
    K=defaultdict(int)
    constant=0
    for u in part:
        side,x=divmod(u,n)
        if n*(1-side)+x not in part and (x+1)%n not in R:
            constant+=1
            for v in D.get((x+1)%n, ()):K[v]-=1
        d=k if side else 1
        for inc in (-d,d):
            y=(x+inc)%n
            if side*n+y in part:continue
            idx=x if inc==d else y
            t=(-(idx+1)*k if side else idx+1)%n
            A,z=maps[side]
            p=A[bisect_right(A,t)-1]
            c=(t-p)%n%2
            constant+=c
            K[z[p]]+=1-2*c
    M.row([(x,c) for x,c in K.items() if c],1-constant,np.inf)


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("a",type=int);p.add_argument("--b",type=int,default=24)
    p.add_argument("--time",type=int,default=90);p.add_argument("--window",type=int,default=5)
    p.add_argument("--samples",type=int,default=3)
    p.add_argument("--repeat",type=int,default=4)
    z=p.parse_args()
    M,S,T,meta = model(z.a,z.b,z.samples,z.window)
    V=list(S.values())+list(T.values())
    for trial in range(z.repeat):
        res=M.solve(z.time)
        if res.x is None:
            print(trial,res.message,flush=True);break
        active={i for i in V if res.x[i]>.5}
        d=[u for u,i in S.items() if i in active]
        ends=[u for u,i in T.items() if i in active]
        cts=[]
        for G in meta:
            a=G[0]
            _,_,_,_,A=build(a,z.b,d,ends)
            C=classes(A)
            cts.append(len(C))
            if len(C)>1:
                C.sort(key=len)
                for part in C[:-1]:add_cuts(M,part,G)
        print(f"a={z.a} trial={trial} optimal={res.success} components={cts} D={d} E={ends}",flush=True)
        if max(cts)==1:break
