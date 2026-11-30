#!/usr/bin/env python3
from functools import lru_cache
from itertools import product
import sys
L=(0,2,1,3);R=(0,3,1,2)
@lru_cache(None)
def F(t,k):
    if isinstance(t,int):return frozenset({tuple(int(x==t) for x in range(k))})
    a,b=(F(x,k) for x in t)
    return frozenset(tuple(u[x]^v[y] for x,y in zip(z,w))
        for u,v in ((L,R),(R,L)) for z in a for w in b)
def words(t):
    tree=[];edges=[]
    def run(p):
        i=len(tree);tree.append(p if isinstance(p,int) else None)
        if not isinstance(p,int):
            for z in p:edges.append((i,run(z)))
        return i
    run(t)
    return tree,edges
@lru_cache(None)
def cut(t,M,cap):
    nodes,edges=words(t);i=[j for j,x in enumerate(nodes) if x is None]
    res=[cap,cap]
    for m in range(1<<len(i)):
        val=[(M>>x)&1 if x is not None else 0 for x in nodes]
        for j,x in enumerate(i):val[x]=m>>j&1
        n=sum(val[x]!=val[y] for x,y in edges)
        for v in (0,1):res[v]=min(res[v],n+(val[0]!=v))
    return tuple(res)
def signature(t):
    W={w[1] for w in F(t,2)}
    return (sum(1<<q for q in W),cut(t,2,3))
have={signature(t):t for t in (0,1)}
while True:
    n=len(have)
    for a,b in product(tuple(have.values()),repeat=2):
        t=(a,b);s=signature(t)
        have.setdefault(s,t)
    if len(have)==n:break
expected={1:{(0,1)},2:{(1,0)},12:{(1,1)},13:{(2,1)},14:{(1,2)},15:{(2,2),(2,3),(3,2),(3,3)}}
assert set(have)=={(a,b) for a,A in expected.items() for b in A}
print("independent literal both-label witnesses for all nine cap3 scalars",sorted(have.items()))

T=((((2,0),1),((1,0),2)),(2,1))
A=(T,(3,(4,5)))
B=((T,0),(3,(4,5)))
P=F(A,6)
assert P==F(B,6) and len(P)==120
assert set(x for x in range(6) if any(w[x] for w in P))==set(range(6))
def has_period(P):
    return any(all(tuple(x^(p if j in (a,b) else 0) for j,x in enumerate(w)) in P
                   for p in (1,2) for w in P)
               for a in range(6) for b in range(a+1,6))
assert not has_period(P)
assert cut(A,1,3)==(2,3) and cut(B,1,3)==(3,3)
assert all(cut(A,m,2)==cut(B,m,2) for m in range(1,32))
print("period-free six-mark equal-profile counterexample to cap3 recovery",
      len(P),"loads",cut(A,1,3),cut(B,1,3))

if len(sys.argv)>1:
    tot=0;D={}
    for l in open(sys.argv[1]):
        f,c,n=l.split();f,c=int(f,16),int(c,16)
        x=0
        for i in range(1,8):
            words=set()
            for t in range(64):
                if f>>t&1:
                    p,v=divmod(t,8)
                    words.add(2*((p&i).bit_count()&1)+((v&i).bit_count()&1))
            s=sum(1<<x for x in words); a,b=divmod((c>>(5*(i-1)))&31,5)
            assert s in expected
            if s==15: assert min(a,b)>=2 and abs(a-b)<=1
            else: assert (a,b) in expected[s]
            x|=(5*min(2,a)+min(2,b))<<(5*(i-1));tot+=1
        assert D.setdefault(f,x)==x
    assert tot==264586 and len(D)==9265
    print("optional exact cap-four table cross-check",tot,"scalar cuts; exactly",len(D),"profile-determined cap2 rows")

# Lossless representation on the two genuinely different six-mark cut vectors.
from codec import compress, hydrate
def packed(W):
    return sum(1 << (sum((u>>1&1)<<i for i,u in enumerate(w[:5]))*32+
                     sum((u&1)<<i for i,u in enumerate(w[:5]))) for w in W)
for t in (A,B):
    f=packed(F(t,6))
    for cap in (2,3,4):
        r=[list(cut(t,m,cap)) for m in range(1,32)]
        assert hydrate(f,6,cap,compress(f,6,cap,r))==r
print("codec losslessly round-trips all cap2,cap3,cap4 six-mark fixture coordinates")

allow=[sum(1<<a for a in range(64) if not a&s) for s in range(64)]
def clades(t):
    if isinstance(t,int):
        s=1<<t;return (s,1<<s)
    (a,x),(b,y)=map(clades,t)
    return (a|b,(1<<(a|b))|(x&allow[b])|(y&allow[a]))
def direct_clades(t):
    v,e=words(t); root_children={j:[] for j in range(len(v))}
    for a,b in e:root_children[a].append(b)
    result=0
    for u in range(len(v)):
        inside=set();to=[u]
        while to:
            w=to.pop();inside.add(w);to.extend(root_children[w])
        a,b=0,0
        for j,label in enumerate(v):
            if label is not None:
                if j in inside:a|=1<<label
                else:b|=1<<label
        if not a&b:result|=1<<a
    return result
def clade_cut(s,L,m):
    x=m&s;y=s^x
    if not x:return (0,1)
    if not y:return (1,0)
    return (1 if L>>x&1 else 2,1 if L>>y&1 else 2)
for t in (A,B,*have.values()):
    s,LC=clades(t)
    assert LC==direct_clades(t)
    fam=[q for q in range(1,64) if LC>>q&1]
    assert all((x&y) in (0,x,y) for x in fam for y in fam)
    assert all(clade_cut(s,LC,m)==cut(t,m,2) for m in range(1,32))
print("mark-closed physical subtrees and constant-time laminar update agree on all fixtures")
from codec import thresholds, merge_thresholds
for t in (A,B,*have.values()):
    if isinstance(t,int):continue
    x,y=t
    for cap in (2,3,4):
        mk=lambda z:thresholds([cut(z,m,cap) for m in range(1,32)],cap)
        assert merge_thresholds(mk(x),mk(y))==mk(t)
print("bitwise threshold convolutions reproduce each cap2,cap3,cap4 physical fixture")

from codec import context_caps
for arms in [(A,1,2),(B,(1,3),(2,5)),((0,1),(2,(3,4)),(0,5)),
             (((0,1),2),((0,3),4),((1,2),(3,(4,5))))]:
    S=[clades(t)[0] for t in arms]
    caps=context_caps(S,6)
    for i,m in enumerate(range(1,32)):
        values=[cut(t,m,4) for t in arms]
        for s in (0,1):
            a=sum(v[s] for v in values)
            b=sum(min(v[s],p[i]) for v,p in zip(values,caps))
            assert (a>=4)==(b>=4)
print("simultaneous per-mask context caps preserve all paired terminal sums")
