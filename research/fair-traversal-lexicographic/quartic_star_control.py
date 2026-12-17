#!/usr/bin/env python3
"""Solver-free replay of the finite quartic star table and root fixtures."""
from itertools import product, combinations
from fractions import Fraction as R
from pathlib import Path
from collections import Counter
from math import lcm
from random import Random
import json

DIR=Path(__file__).parent
PS=tuple(combinations(range(4),2))
def read(name):return json.loads((DIR/name).read_text())
def vec(s):return tuple(int(x)for x in s)
def component(E,n):
    S={0}
    for _ in range(n-1):
        for a,b in E:
            if a in S or b in S:S.update((a,b))
    return len(S)==n
def affine(z):
    return [R(16,15)-R(3,10)*(z[i]+z[j])+R(sum(z),10)for i,j in PS]
def check_table():
    D={vec(z):[(vec(y),R(n,d))for y,n,d in rows]
       for z,rows in read('QUARTIC-STAR-TABLE.json').items()}
    allz={z for z in product(range(3),repeat=4)
          if tuple(sorted(z))==z and sum(z)>=2 and sum(z)%2==0}
    assert set(D)==allz
    for z,rows in D.items():
        assert sum(w for _,w in rows)==1
        for y,w in rows:
            assert w>0 and len(y)==6 and all(t>=0 for t in y)
            deg=[sum(t for (i,j),t in zip(PS,y) if a in (i,j))for a in range(4)]
            assert min(deg)>=1 and all(a+b in (2,4)for a,b in zip(z,deg))
            assert component([e for e,t in zip(PS,y) if t],4)
        assert [sum(w*y[i] for y,w in rows)for i in range(6)]==affine(z)
    print(len(D),'star cases;',sum(map(len,D.values())),'exact connected multigraph atoms',flush=True)
    return D

def choose(a,rng):
    d=lcm(*(w.denominator for _,w in a));j=rng.randrange(d)
    for x,w in a:
        j-=w*d
        if j<0:return x
    raise AssertionError()

def full(n,E,T,D,rng):
    I=[tuple(i for i,e in enumerate(E) if v in e)for v in range(n)]
    assert all(len(U)==4 for U in I)
    assert min(sum(((s>>x)^(s>>y))&1 for x,y in E)for s in range(1,1<<(n-1)))==4
    assert all(x!=y and 0<=x<n and 0<=y<n for x,y in E)
    m=len(E)
    assert sum(R(a,b)for _,a,b,_ in T)==1
    assert all(sum(R(a,b)for s,a,b,_ in T if s>>i&1)==R(n-1,2*n)for i in range(m))
    def parity(s):return tuple(sum(s>>i&1 for i in U)%2 for U in I)
    old=Counter();Jcount=0
    for s,a,b,J in T:
        assert s.bit_count()==n-1 and 0<s<1<<m and component([e for i,e in enumerate(E) if s>>i&1],n)
        assert a>0 and b>0 and sum(R(a,b)for _,a,b in J)==1
        assert all(sum(R(a,b)for j,a,b in J if j>>i&1)<=R(1,4)for i in range(m))
        for j,c,d in J:
            assert c>0 and d>0 and 0<=j<1<<m and parity(j)==parity(s)
            z=tuple((s>>i&1)+(j>>i&1)for i in range(m))
            old[z]+=R(a,b)*R(c,d)
            Jcount+=1
    desired=R(8,9)
    mu=[sum(w*z[i] for z,w in old.items())for i in range(m)]
    zero=[sum(w for z,w in old.items() if z[i]==0)for i in range(m)]
    assert all(0<=u<=R(3,4) and q>=1-u for u,q in zip(mu,zero))
    beta=[(desired-u)/(2*q) for u,q in zip(mu,zero)]
    assert all(0<=a<=1 for a in beta)
    assert all(u+2*q*b==desired for u,q,b in zip(mu,zero,beta))
    Hcount=0;seen=set()
    # Enumerate augmentation exactly only on each hub's four variables.
    for U in I:
        marg=Counter()
        for z,w in old.items():
            form=[list(((z[i],R(1)),) if z[i] else ((0,1-beta[i]),(2,beta[i])))for i in U]
            for atom in product(*form):
                z0=tuple(x for x,w in atom)
                q=w
                for _,v in atom:q*=v
                if not q:continue
                p0=sorted(range(4),key=z0.__getitem__)
                sortedz=tuple(z0[i]for i in p0)
                seen.add(sortedz)
                ys=D[sortedz]
                for y,t in ys:
                    for (i,j),k in zip(PS,y):marg[tuple(sorted((p0[i],p0[j])))]+=q*t*k
        assert all(marg[e]==desired for e in PS)
        Hcount+=len(PS)
    # Independently build concrete connected Euler multigraphs and actual
    # expansions. Parallel edges are represented by repeated adjacency entries.
    P=[(v,i)for v,U in enumerate(I)for i in U]
    double=0
    for _ in range(160):
        z=list(choose(list(old.items()),rng))
        for i in range(m):
            if not z[i] and rng.randrange(beta[i].denominator)<beta[i].numerator:z[i]=2
        A={v:[]for v in P};size=0
        def add(u,v,k):
            nonlocal size,double
            if k>1:double+=1
            A[u].extend([v]*k);A[v].extend([u]*k);size+=k
        for i,(u,v)in enumerate(E):add((u,i),(v,i),z[i])
        for v,U in enumerate(I):
            W=sorted(U,key=z.__getitem__)
            y=choose(D[tuple(z[e]for e in W)],rng)
            for (i,j),k in zip(PS,y):add((v,W[i]),(v,W[j]),k)
        d={u:len(N)for u,N in A.items()}
        assert set(d.values())<={2,4}
        stack=[P[0]];tour=[]
        while stack:
            v=stack[-1]
            if A[v]:u=A[v].pop();A[u].remove(v);stack.append(u)
            else:tour.append(stack.pop())
        assert len(tour)==size+1 and tour[0]==tour[-1]
        path={u:([(0,1)]if d[u]==2 else [(0,),(1,)])for u in P}
        out=[(u,x)for u in tour[:-1]for x in path[u].pop()]
        assert len(set(out))==len(out)==2*len(P)
        for ((u,i),x),((v,j),y) in zip(out,out[1:]+out[:1]):
            assert u==v or i==j
            if (u,i)==(v,j):assert x!=y
    assert 2*(1-desired)==desired/4==R(2,9)
    return len(T),Jcount,m,Hcount,len(seen),160,double

if __name__=='__main__':
    D=check_table();rng=Random(220049)
    A=[full(n,E,T,D,rng)for n,E,T in read('QUARTIC-TREE-JOIN-FIXTURES.json')]
    print('fixture rows',A,flush=True)
    print(len(A),'roots; tree atoms, tree-join atoms, exact low and high marginals,')
    print('sum occupied local types, literal product cycles, repeated edge sites:',*map(sum,zip(*A)))
