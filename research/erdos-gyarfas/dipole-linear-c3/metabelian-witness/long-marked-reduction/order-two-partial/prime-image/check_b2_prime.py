"""Independent signed suffix and exact relation replay of order-two C3-image slits."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import gcd
from pathlib import Path
from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form
import json,sys
p,l=map(int,sys.argv[1:3])
assert p in (5,7) and 1<=l<p and l!=p-1
def series(n):
    return n%p if l==1 else (pow(l,n,p)-1)*pow(l-1,-1,p)%p
e=(0,0,1);zero=(0,0,0)
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
@lru_cache(maxsize=6000)
def baseline(cols):
    if not cols:return ()
    V=hermite_normal_form(Matrix(3,len(cols),lambda i,j:cols[j][i]))
    return tuple(tuple(int(V[i,j])for i in range(3))for j in range(V.cols))

@lru_cache(maxsize=6000)
def idx(B):
    if not B:return 1
    V=Matrix(3,len(B),lambda i,j:B[j][i])
    g=0
    for J in combinations(range(3),len(B)):
        g=gcd(g,int(V.extract(J,tuple(range(len(B)))).det()))
    return g

@lru_cache(maxsize=60000)
def member(H,x):
    Q=baseline(H+(x,))
    if len(H)!=len(Q):return False
    t,u=divmod(idx(H),idx(Q));assert t>0 and u==0
    return (t&(t-1))==0

def profile(origin,root,w,i,j):
    assert len(w) in (4,8,16,32)
    assert all(c in (0,1,2) and c!=d for c,d in zip(w,w[1:]+w[:1]))
    s,r=0,origin; A=[];B=[(s,r,zero)];raw=0
    for col in w:
        if col==1:A.append((r,1-2*s))
        elif col==2:
            assert (s,r) in ((0,0),(1,1))
            r^=1
        s^=1
        z=0;a=b=t=0
        for layer,d in reversed(A):
            u=z-int(d<0)
            t+=d*series(u)*(i if layer==0 else j)
            a+=d*(layer==0);b+=d*(layer==1);z+=d
        raw+=((t+root*series(z))-raw)%p
        B.append((s,r,(a,b,raw)))
    assert B[0][:2]==B[-1][:2]
    R=set()
    for a,b in combinations(B[:-1],2):
        if a[:2]!=b[:2]:continue
        d=sub(a[2],b[2]);assert d!=zero
        R.add(max(d,sub(zero,d)))
    return B[-1][2],tuple(sorted(R))

def verify(path,i,j):
    D=charts[Path(path).stem];seen={};counts=Counter();depth=[0]
    def go(z,H,k):
        depth[0]=max(depth[0],k)
        if z in seen:
            assert seen[z]==H
            return
        assert 0<=z<len(D)
        seen[z]=H
        clash=member(H,e) or any((a*i+b*j+(l-1)*c)%p for a,b,c in H)
        parallel=any(member(H,(a,b,c)) for a,b in ((1,0),(0,1)) for c in range(p))
        node=D[z]
        if node is None:
            assert clash or parallel
            counts["contradiction"]+=1
            return
        assert not clash and not parallel
        origin,root,w,links=node
        assert origin in (0,1) and 0<=root<p
        f,Q=profile(origin,root,w,i,j)
        assert member(H,f) and len(Q)==len(links)
        counts[len(w)]+=1
        for d,v in zip(Q,links):
            assert not member(H,d)
            U=baseline(H+(d,));assert U!=H
            go(v,U,k+1)
    go(0,((0,0,p),),0)
    assert len(seen)==len(D)
    print("PASS",p,l,i,j,len(D),dict(counts),"depth",depth[0])
    return len(D)

charts=json.loads(Path("charts.json").read_text())
assert len(charts)==50 and sum(map(len,charts.values()))==4510
total=sum(verify(f'b2-prime-{p}-{l}-{i}-{j}.json',i,j)
    for i,j in [(0,1)]+[(1,j) for j in range(p) if j!=1])
print("total",p,l,total)
