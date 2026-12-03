#!/usr/bin/env python3
"""Independent arithmetic replay of the regular metabelian K3,3 reduction."""
from itertools import combinations,product
from pathlib import Path
from math import gcd
from collections import defaultdict
import runpy,json,subprocess

D=Path(__file__).resolve().parent
def load(piece,local):
    return next(p for q in [piece,local] if (p:=D.parent/q).is_dir())

def primes(n):
    n=abs(n);S=set();p=2
    while p*p<=n:
        if n%p==0:
            S.add(p)
            while n%p==0:n//=p
        p+=1
    if n>1:S.add(n)
    return S

def dihedral():
    data=json.loads((D/'dihedral-local.json').read_text())
    A=set();failed=set()
    for z in data:
        t,b=z['t'],z['swap'];assert (t,b) not in A;A.add((t,b))
        first,second=((1,t),(0,1)) if b else ((0,1),(1,t))
        raw=[(0,0),first,second]
        labels=[[0,1,0],[1,2,0],[0,3,0],[1,4,0],[2,5,0],[3,4,1],[4,5,2]]
        def mul(a,b):
            x,s=a;y,t=b
            return x+(-y if s else y),s^t
        def inv(a):
            x,s=a
            return x if s else -x,s
        E={};N={}
        for a,b,k in labels:
            E[a,b]=raw[k];E[b,a]=inv(raw[k])
            N[a,b]=k;N[b,a]=-k
        def walk(l,g):
            out=[(l[0],g)]
            for v,w in zip(l,l[1:]):
                g=mul(g,E[v,w]);out.append((w,g))
            return out
        B=None
        for r in z['charts']:
            W=r['W'];n=len(W)
            assert n>=4 and not n&(n-1) and len(r['bridge'])==n+1
            X=walk(W+[W[0]],(0,0));assert X.pop()==X[0]
            vals=[sum((int(N[u,v]==k)-int(N[u,v]==-k)) for u,v in zip(W,W[1:]+[W[0]]))for k in (1,2)]
            assert all(x%2==0 for x in vals)
            root=X[r['start']];assert root[0]==r['bridge'][0]
            U=walk(r['bridge'],root[1])
            h=mul(U[-1][1],inv(X[r['end']][1]))
            Y=[(site,mul(h,a))for site,a in X]
            assert U[-1]==Y[r['end']]
            S=X+U[1:-1]+Y
            assert len(set(S))==len(S)
            P=set()
            for (a,(b,c)),(x,(y,z0))in combinations(S,2):
                if a==x and c==z0:P|=primes(b-y)
            B=P if B is None else B&P
        B-= {2};assert sorted(B)==z['remains']
        failed|={(p,t)for p in B}
    assert A==set(product(range(2),[False,True]))
    assert failed=={(p,t)for t in (0,1)for p in (3,5,7)}|{(11,0)}
    return sorted(failed)

def angular():
    data=json.loads((D/'rank-three.json').read_text())
    E={}
    def edge(a,b,k=-1):
        E[a,b]=tuple(int(i==k)for i in range(4));E[b,a]=tuple(-x for x in E[a,b])
    for j in range(3,6):edge(0,j)
    edge(1,3);edge(2,3)
    for k,(a,b)in enumerate(product((1,2),(4,5))):edge(a,b,k)
    differences=[]
    for W in data['charts']:
        assert len(W)==6
        n=len(W[0])-1
        assert n>0 and not n&(n-1)
        B={0:(W[0][0],(0,0,0,0))}
        seen={B[0]}
        for (a,b),P in zip(combinations(range(4),2),W):
            site,x=B[a];assert len(P)==n+1 and P[0]==site
            S=[]
            for u,v in zip(P,P[1:]):
                x=tuple(a+b for a,b in zip(x,E[u,v]));S.append((v,x))
            if b in B:assert B[b]==S[-1]
            else:
                assert S[-1]not in seen;B[b]=S[-1];seen.add(S[-1])
            J=set(S[:-1]);assert len(J)==n-1 and not seen&J
            seen.update(J)
        assert len(seen)==6*n-2
        differences.append({tuple(a-b for a,b in zip(x,y))for (u,x),(v,y)in combinations(seen,2)if u==v})
    def prim(u):
        j=gcd(*u);assert j
        if next(a for a in u if a)<0:j=-j
        return tuple(x//j for x in u)
    def norm(u,p):
        a=tuple(x%p for x in u)
        h=next((v for v in a if v),0)
        return tuple(x*pow(h,-1,p)%p for x in a)if h else a
    U=[set(map(prim,S))for S in differences]
    assert len(U)==11 and not set.intersection(*U)
    P=set()
    for S in differences:
        for v in S:P|=primes(gcd(*v))
    for a,b in product(U[0],set.union(*U)):
        P|=primes(gcd(*(a[i]*b[j]-a[j]*b[i]for i,j in combinations(range(4),2))))
    assert sorted(P)==data['primes']==[2,3]
    for p in P-{2}:
        R=None
        for S in differences:
            V={norm(v,p)for v in S}
            if (0,0,0,0)in V:continue
            R=V if R is None else R&V
        assert R==set()
    print("11 exact integer angular charts; all rank-three lines at odd primes")

def exterior():
    Z=(0,0,0,0);A=[tuple(int(i==j)for i in range(4))for j in range(4)]
    G=[[Z,Z,Z],[Z,A[0],A[1]],[Z,A[2],A[3]]]
    S=[]
    for i,j in product(range(3),repeat=2):
        M=[tuple(a-b+c-d for a,b,c,d in zip(G[i][j],G[u][j],G[u][v],G[i][v]))
           for u in range(3)if u!=i for v in range(3)if v!=j]
        for x,y in [(M[0],M[3]),(M[1],M[2])]:
            S.append([x[a]*y[b]-x[b]*y[a] for a,b in combinations(range(4),2)])
    from sympy import Matrix,ZZ
    from sympy.matrices.normalforms import smith_normal_form
    R=smith_normal_form(Matrix(S),domain=ZZ)
    assert [abs(R[i,i])for i in range(6)]==[1]*6
    print("opposite gain pairs detect rank two in every characteristic")

stop=load('erdos-gyarfas-ladder-cyclic-scalar-through-fifteen','ladder-orders-three-four-publish')
D0=load('erdos-gyarfas-ladder-small-cyclic-scalar-atlas','ladder-small-scalar-publish')
low=runpy.run_path(str(stop/'verify.py'))['bad']
later=json.loads((D0/'charts.json').read_text())['residual']
A={(q,u,t,p,x)for h,q,u,t,p,d,x in low if h=='theta'}
A|={(q,u,t,p,x)for h,q,u,t,p,x in later if h=='theta'}
B=dihedral()
print("four even-winding dihedral atlas charts; residual primes 3,5,7,11")
angular();exterior()
runpy.run_path(str(D/'verify-sign.py'))
subprocess.run(['node',str(D/'verify-finite.cjs')],input=json.dumps(dict(angleBad=sorted(A),signBad=B)),text=True,check=True)
