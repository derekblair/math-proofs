"""Literal replay, independent suffix evaluation and dyadic-denominator membership."""
from collections import Counter
from functools import lru_cache
from itertools import product,combinations
from pathlib import Path
from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form
import json,sys
charts=json.loads(Path(__file__).with_name('charts.json').read_text())

@lru_cache(maxsize=30000)
def canonical(B,D):
    Q=hermite_normal_form(Matrix(D,len(B),lambda i,j:B[j][i]))
    return tuple(tuple(int(Q[i,j]) for i in range(D)) for j in range(Q.cols))
@lru_cache(maxsize=30000)
def solve_structure(H):
    # Select independent rows once, and use exact inverse ratios.
    D=len(H[0]);s=len(H)
    Q=Matrix(D,s,lambda i,j:H[j][i])
    for inds in combinations(range(D),s):
        A=Q[list(inds),:]
        if A.det():
            R=A.inv()
            from math import lcm
            d=lcm(*(int(x.q) for x in R))
            C=tuple(tuple(int(d*R[i,j]) for j in range(s)) for i in range(s))
            return inds,d,C
    raise AssertionError('HNF columns not independent')
@lru_cache(maxsize=150000)
def member(H,x):
    from math import gcd
    inds,d,C=solve_structure(H)
    y=[sum(t*x[j] for t,j in zip(r,inds)) for r in C]
    if any(sum(u*v for u,v in zip(col,y))!=d*z for col,z in zip(zip(*H),x)):return False
    for r in y:
        m=d//gcd(d,r)
        if m&(m-1):return False
    return True

def generators(label):
    D=1 if label=='C9' else 2;m=9 if D==1 else 3
    V=tuple(product(range(m),repeat=D))
    Z=(0,)*D
    def actions():
        if D==1:return [((i,),) for i in range(1,m) if i%3]
        return [((x,y),(u,v)) for x,y,u,v in product(range(3),repeat=4) if (x*v-y*u)%3]
    G=actions();I=tuple(tuple(int(i==j) for j in range(D))for i in range(D))
    def at(g,x):return tuple(sum(a*b for a,b in zip(u,x))%m for u in g)
    def mm(G,H):return tuple(tuple(z)for z in zip(*(at(G,c) for c in zip(*H))))
    inv={a:next(b for b in G if mm(a,b)==I)for a in G}
    skip=tuple(tuple((-x)%m for x in row)for row in I)
    todo=[]
    for A in G:
        if A==skip:continue
        if A!=min(mm(mm(B,A),inv[B])for B in G):continue
        B=[C for C in G if mm(A,C)==mm(C,A)]
        cases=[]
        for u,v in product(V,repeat=2):
            if u==v:continue
            if (u,v)!=min((at(C,u),at(C,v)) for C in B):continue
            cases.append((u,v))
        todo.append((m,D,V,Z,A,inv[A],cases))
    return todo

def nxt(B,x,m):
    return tuple(sum(u*v for u,v in zip(r,x))%m for r in B)
def plus(a,b,m,k=1):return tuple((u+k*v)%m for u,v in zip(a,b))
def diff(a,b):return tuple(u-v for u,v in zip(a,b))

def check(kind,idx,data,i0,i,j):
    m,D,V,Z,A,Ai=data[:6];dim=D+2
    L=charts[f'{kind}-{idx}-{i0}']
    H0=tuple(tuple(m*int(a==b)for a in range(dim))for b in range(2,dim))
    @lru_cache(maxsize=None)
    def sigma(q,x):
        if q==0:return Z
        if q>0:return plus(x,sigma(q-1,nxt(A,x,m)),m)
        x=nxt(Ai,x,m)
        return plus(sigma(q+1,x),x,m,-1)
    def N(a):
        u,v,*x=a
        return plus(plus(plus(nxt(A,x,m),x,m,-1),i,m,u),j,m,v)
    def profile(origin,start,w):
        assert len(w) in (4,8,16,32)
        assert all(c in (0,1,2) and c!=d for c,d in zip(w,w[1:]+w[:1]))
        s,r=0,origin
        tape=[];P=[(s,r,(0,0,*Z))]
        for c in w:
            if c==1:tape.append((r,1-2*s))
            if c==2:assert s==r;r^=1
            s^=1;x=y=q=0;value=Z
            for row,sgn in reversed(tape):
                value=plus(value,sigma(q-(sgn<0),(i,j)[row]),m,sgn)
                q+=sgn
                if row==0:x+=sgn
                else:y+=sgn
            value=plus(value,sigma(q,tuple(start)),m)
            P.append((s,r,(x,y,*value)))
        assert P[0][:2]==P[-1][:2]
        Q=set()
        for a,b in combinations(P[:-1],2):
            if a[:2]!=b[:2]:continue
            z=diff(a[2],b[2]);assert any(z)
            Q.add(max(z,tuple(-u for u in z)))
        return P[-1][2],sorted(Q)
    seen={}; count=Counter()
    def walk(idx,H):
        if idx in seen:assert seen[idx]==H;return
        seen[idx]=H
        assert 0<=idx<len(L)
        t=L[idx]
        bad=any(N(d)!=Z for d in H)
        if not bad:
            bad=any(member(H,(0,0,*u))for u in V if u!=Z)
        if not bad:
            bad=any(member(H,(u,v,*z))for u,v in ((1,0),(0,1))for z in V)
        if t is None:
            assert bad;count['terminal']+=1;return
        assert not bad
        origin,start,w,edges=t
        assert origin in (0,1) and tuple(start) in V
        z,children=profile(origin,start,w)
        assert member(H,z) and len(children)==len(edges)
        count[len(w)]+=1
        for x,j0 in zip(children,edges):
            assert not member(H,x)
            C=canonical(H+(x,),dim)
            assert H!=C
            walk(j0,C)
    walk(0,H0)
    assert len(seen)==len(L)
    print(kind,idx,i0,len(L),dict(count),flush=True)
    return count

if __name__=='__main__':
    C=Counter()
    expected={f'{kind}-{k}-{r}' for kind in ('C9','C3sq') for k,z in enumerate(generators(kind)) for r in range(len(z[-1]))}
    assert set(charts)==expected and len(expected)==150
    checked=0
    for kind in ('C9','C3sq'):
        for k,z in enumerate(generators(kind)):
            for r,(i,j)in enumerate(z[-1]):
                if len(sys.argv)>1 and (kind!=sys.argv[1] or k!=int(sys.argv[2])):continue
                answer=check(kind,k,z,r,i,j)
                if answer is not None:checked+=1;C+=answer
    if len(sys.argv)==1:assert checked==150
    print('PASS',checked,sum(C.values()),dict(C),flush=True)
