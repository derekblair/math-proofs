#!/usr/bin/env python3
"""Rational local certificates and literal connected Euler expansions."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement,product
from pathlib import Path
from random import Random
from math import lcm
import json
DIR=Path(__file__).parent

def parse(s):return tuple(map(int,s))
def pair(i,j):return tuple(sorted((i,j)))
def target(k,delta,z):
    m=k//2;p=F(delta,2*m*m+delta);beta=m*p/(1+p);lam=1-2*beta
    P=list(combinations(range(k),2))
    y=[(k-2-4*beta)/(k-1)-lam*(z[i]+z[j])/(k-2)+lam*sum(z)/((k-1)*(k-2))for i,j in P]
    b=[beta*(2-t)for t in z]
    return y+b,p

def groups(k,z):
    P=list(combinations(range(k),2))
    return [tuple(z[i]for i in e)for e in P]+[(t,)for t in z]
def group_sums(k,z,atoms):
    C=Counter()
    for key,value in zip(groups(k,z),atoms):C[key]+=value
    return C

def tables():
    data=json.loads((DIR/'EVEN-SUBDIVISION-LOCAL-ATOMS.json').read_text())
    D={}; n_atoms=0;eq=0
    for key,value in data.items():
        k,delta=map(int,key.split(':'));P=list(combinations(range(k),2))
        out={parse(z):[(parse(x),F(a,b))for x,a,b in rows]for z,rows in value.items()}
        assert set(out)=={z for z in combinations_with_replacement(range(3),k) if sum(z)>=2 and sum(z)%2==0}
        D[k,delta]=out
        for z,rows in out.items():
            assert sum(t for x,t in rows)==1
            for x,t in rows:
                assert t>0
                assert len(x)==len(P)+k and all(0<=r<=2 for r in x[:len(P)]) and all(0<=r<=1 for r in x[len(P):])
                assert all(sum(r for (j,h),r in zip(P,x) if i in (j,h))+2*x[len(P)+i]==k-2-z[i] for i in range(k))
            expected=[sum(x[i]*w for x,w in rows)for i in range(len(P)+k)]
            assert group_sums(k,z,expected)==group_sums(k,z,target(k,delta,z)[0])
            n_atoms+=len(rows);eq+=len(group_sums(k,z,expected))
    print('exact tables: local rows, integral cap-two+loop atoms, aggregate equations',
          sum(map(len,D.values())),n_atoms,eq,flush=True)
    return D

def choose(opts,rng):
    d=lcm(*(t.denominator for v,t in opts)); j=rng.randrange(d)
    for v,t in opts:
        j-=t*d
        if j<0:return v
    assert False

def fixture(k,triangle):
    # Literal rational spanning tree plus conditional join distributions.
    n=3 if triangle else 2
    if not triangle:
        E=[(0,1)]*k
        TJ=[((i,),F(1,k),[((j,),F(1,k))for j in range(k)])for i in range(k)]
    else:
        b=k//2
        E=[e for e in ((0,1),(0,2),(1,2))for _ in range(b)]
        U=[list(range(i*b,(i+1)*b))for i in range(3)]
        TJ=[]
        for a0 in range(3):
            a1,a2=[i for i in range(3)if i!=a0]
            J=[((j,),F(1,4))for j in U[a0]]
            if b<4:J += [(e,F(1-b*F(1,4),b*b))for e in product(U[a1],U[a2])]
            TJ += [(T,F(1,3*b*b),J)for T in product(U[a1],U[a2])]
    return n,E,TJ

def run(k,delta,triangle,D,rng):
    n,E,TJ=fixture(k,triangle); N=len(E); m=k//2
    I=[tuple(i for i,e in enumerate(E)if v in e)for v in range(n)]
    assert min(sum(((s>>a)^(s>>b))&1 for a,b in E)for s in range(1,1<<(n-1)))>=4
    assert all(len(U)==k for U in I) and sum(w for T,w,J in TJ)==1
    assert all(sum(w for T,w,J in TJ if i in T)<=F(1,2)for i in range(N))
    old=Counter();P=list(combinations(range(k),2))
    for T,w,J in TJ:
        assert sum(q for A,q in J)==1
        assert all(sum(q for A,q in J if i in A)<=F(1,4)for i in range(N))
        assert len(T)==n-1
        S={0}
        for _ in range(n-1):
            for a,b in (E[i]for i in T):
                if a in S or b in S:S.update((a,b))
        assert len(S)==n
        for A,q in J:
            z=tuple(int(i in T)+int(i in A)for i in range(N))
            assert all(sum(z[i]for i in U)%2==0 for U in I)
            old[z]+=w*q
    p=F(delta,2*m*m+delta);mu=1-p
    oldm=[sum(w*z[i]for z,w in old.items())for i in range(N)]
    zeros=[sum(w for z,w in old.items()if not z[i])for i in range(N)]
    aug=[(mu-r)/(2*s)for r,s in zip(oldm,zeros)]
    assert all(0<=a<=1 and r+2*s*a==mu for a,r,s in zip(aug,oldm,zeros))
    ntypes=set()
    for U in I:
        locals0=Counter()
        for z,w in old.items():locals0[tuple(z[i]for i in U)]+=w
        locals1=Counter()
        for z,w in locals0.items():
            changes=[[(x,F(1))]if x else [(0,1-aug[i]),(2,aug[i])]for i,x in zip(U,z)]
            for a in product(*changes):
                q=w
                for _,u in a:q*=u
                if q:locals1[tuple(x for x,u in a)]+=q
        assert sum(locals1.values())==1
        acc=[F(0)]*(len(P)+k)
        for z,w in locals1.items():
            Z=tuple(sorted(z));ntypes.add(Z)
            assert Z in D
            Y,_=target(k,delta,z)
            for j,x in enumerate(Y):acc[j]+=w*x
        assert all(x+F(2,k-1)==mu for x in acc[:len(P)])
        assert all(x==m*p for x in acc[len(P):])

    V=[(v,e)for v,U in enumerate(I)for e in U]
    H=[(i,i+1)for i in range(0,m,2)]if delta==1 else ([pair(i,(i+1)%m)for i in range(m)] if delta==2 else list(combinations(range(m),2)))
    assert all(sum(i in e for e in H)==delta for i in range(m))
    assert m*p/len(H)==mu/(m*m)==F(2,2*m*m+delta)
    repeated=0;flags=0
    for _ in range(100):
        z=list(choose(list(old.items()),rng))
        for i in range(N):
            if not z[i] and rng.randrange(aug[i].denominator)<aug[i].numerator:z[i]=2
        base={v:[]for v in V};size=0;flag={}
        def add(a,b,t):
            nonlocal repeated,size
            base[a].extend([b]*t);base[b].extend([a]*t);size+=t
            repeated+=t>1
        for e,(a,b)in enumerate(E):add((a,e),(b,e),z[e])
        for v,U in enumerate(I):
            W=sorted(U,key=z.__getitem__);Z=tuple(z[i]for i in W)
            for c in range(3):
                ix=[i for i,w in enumerate(Z)if w==c];gg=[W[i]for i in ix];rng.shuffle(gg)
                for i,w in zip(ix,gg):W[i]=w
            x=choose(D[Z],rng)
            C=list(U);rng.shuffle(C);reserve={pair(i,j)for i,j in zip(C,C[1:]+C[:1])}
            for (i,j),t in zip(P,x):add((v,W[i]),(v,W[j]),t+(pair(W[i],W[j])in reserve))
            flag.update({(v,i):b for i,b in zip(W,x[len(P):])})
        assert all(len(A)==k-2*flag[v]for v,A in base.items())
        flags+=sum(flag.values())
        stack=[V[0]];tour=[]
        while stack:
            v=stack[-1]
            if base[v]:u=base[v].pop();base[u].remove(v);stack.append(u)
            else:tour.append(stack.pop())
        assert len(tour)==size+1 and tour[0]==tour[-1]
        paths={}
        for v in V:
            if flag[v]:
                h=rng.choice(H);P0=[h if rng.randrange(2)else h[::-1]]+[(i,)for i in range(m)if i not in h]
            else:P0=[(i,)for i in range(m)]
            rng.shuffle(P0);paths[v]=P0
        out=[(v,i)for v in tour[:-1]for i in paths[v].pop()]
        assert len(set(out))==len(out)==len(V)*m
        for ((v,e),i),((w,f),j) in zip(out,out[1:]+out[:1]):
            if (v,e)==(w,f):assert pair(i,j)in H
            else:assert e==f or v==w
    return len(old),N,n*len(P),len(ntypes),100,repeated,flags

if __name__=='__main__':
    D=tables();rng=Random(2876200);A=[]
    for (k,delta),table in D.items():
        for tri in (False,True):
            X=run(k,delta,tri,table,rng);A.append(X)
            print('k,delta,triangle',k,delta,int(tri),'controls',*X,flush=True)
    print('Totals: states, low edges, high edges, local types summed, literal cycles, repeated sites, dimers')
    print(*map(sum,zip(*A)))
