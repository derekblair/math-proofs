"""Exact rational minimization of a quadratic over a coordinate box."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import sys

def solve(A,b):
    d=len(b)
    V=[list(row)+[rhs] for row,rhs in zip(A,b)]
    for i in range(d):
        p=next((j for j in range(i,d) if V[j][i]),None)
        if p is None:return None
        V[p],V[i]=V[i],V[p]
        z=V[i][i]
        for j in range(i,d+1):V[i][j]/=z
        for k in range(d):
            if k==i or not V[k][i]:continue
            z=V[k][i]
            for j in range(i,d+1):V[k][j]-=z*V[i][j]
    return [V[i][-1] for i in range(d)]

def objective(M,l,c,a):
    return c+sum(x*y for x,y in zip(l,a))+sum(
        M[i][j]*x*y for i,x in enumerate(a) for j,y in enumerate(a) if x and y)

def box_min(M,l,c):
    d=len(l)
    assert all(M[i][j]==M[j][i] for i in range(d) for j in range(d))
    value,point=None,None
    # -1 leaves a variable free; 0 and 1 both pin it to a face.
    for face in product((-1,0,1),repeat=d):
        rest=[i for i,x in enumerate(face) if x==-1]
        ones=[i for i,x in enumerate(face) if x==1]
        M0=[[M[i][j] for j in rest] for i in rest]
        l0=[-l[i]/2-sum(M[i][j] for j in ones) for i in rest]
        x=solve(M0,l0)
        if x is None or any(not 0<=a<=1 for a in x):continue
        p=list(map(F,face))
        for i,a in zip(rest,x):p[i]=a
        k=objective(M,l,c,p)
        if value is None or k<value:value,point=k,p
    return value,point

def extract(fun,d):
    P=[F(0)]*d
    c=fun(P); l=[F(0)]*d; M=[[F(0)]*d for _ in range(d)]
    for i in range(d):
        P[i]=F(1);plus=fun(P);P[i]=F(-1);minus=fun(P);P[i]=F(0)
        l[i]=(plus-minus)/2
        M[i][i]=(plus+minus)/2-c
    for i in range(d):
        P[i]=F(1)
        for j in range(i):
            P[j]=F(1)
            M[i][j]=M[j][i]=(fun(P)-c-l[i]-l[j]-M[i][i]-M[j][j])/2
            P[j]=F(0)
        P[i]=F(0)
    return M,l,c

def check_fixture(rows):
    n,m=map(int,rows[0].split());e=F(m,n*n)
    assert n==100 and m==1100
    es=[tuple(map(int,row.split())) for row in rows[1:]]
    assert len(es)==len(set(es))==m
    N=[set() for _ in range(n)]
    for u,v in es:N[u].add(v);N[v].add(u)
    assert all(len(a)==22 for a in N)
    rs=(0,1,24,29)
    C=[sum((v in N[r])<<j for j,r in enumerate(rs)) for v in range(n)]
    W=sorted(set(C));d=len(W)
    C=[W.index(i) for i in C]
    w=[F(C.count(i),n) for i in range(d)]
    t=F(1,200); c=F(221,n*n)
    def value(a):
        s=sum(p*x for p,x in zip(w,a))
        h=(1+1/(2*t))*(s-F(1,2))**2+F(1,4)+t/2
        z=[x-s for x in a]
        return sum(z[C[u]]*z[C[v]] for u,v in es)/(n*n)+(e-4*c)*h
    p=[{0:F(1),2:F(1),1:F(2,5)}.get(i,F(0)) for i in W]
    assert value(p)==F(-23,500000)
    M,b,k=extract(value,d)
    assert objective(M,b,k,p)==value(p)
    low,a=box_min(M,b,k)
    assert low==value(a)
    assert low<=value(p)
    print('Profile masks:',W)
    print('Exact continuous minimum of one necessary polynomial:',low)
    print('One selector attaining it:',[str(x) for x in a])
    binary=min(value(list(map(F,x))) for x in product((0,1),repeat=d))
    assert binary>0
    print('Exact binary minimum of the same necessary polynomial:',binary)

# Singular minimizer fiber and a one-coordinate interior solution.
assert box_min([[F(1),F(-1)],[F(-1),F(1)]],[F(0),F(0)],F(0))[0]==0
assert box_min([[F(1)]],[F(-1,2)],F(1,16))[0]==0
check_fixture(sys.stdin.read().splitlines())
