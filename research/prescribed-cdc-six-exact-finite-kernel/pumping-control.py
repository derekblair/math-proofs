#!/usr/bin/env python3
from functools import lru_cache
from itertools import product, combinations
from random import Random

rng=Random(12266946179)
def tau(w):p,v=w;return p,p^v
def combine(P,Q):
    n={(v^b,p^a^b) for (p,v),(a,b) in product(P,Q)}
    return frozenset(n|{tau(w) for w in n})
@lru_cache(None)
def F(T):
    if isinstance(T,int):return frozenset({(0,1<<T)})
    return combine(F(T[0]),F(T[1]))
@lru_cache(None)
def S(T):
    if isinstance(T,int):return 1<<T
    return S(T[0])|S(T[1])
def E(T):return 1 if isinstance(T,int) else E(T[0])+E(T[1])
def update(c,s):
    a,b=c;d,e=s
    return min(4,a+d,1+b+e),min(4,b+e,1+a+d)
@lru_cache(None)
def C(T,mask):
    if isinstance(T,int):
        r=(mask>>T)&1
        return (r,1-r)
    p,q=T
    return update(C(p,mask),C(q,mask))
def summary(T):
    return F(T),S(T),tuple(C(T,m) for m in range(1,32))
def build(a):
    if len(a)==1:return a[0]
    j=rng.randrange(1,len(a))
    return build(a[:j]),build(a[j:])
def mk(mask,extra=1):
    y=[i for i in range(6) if mask>>i&1]
    a=y+rng.choices(y,k=extra)
    rng.shuffle(a)
    return build(a)
def positions(mask):return [i for i in range(6) if mask>>i&1]
def pure(P,i,j):
    d=(1<<i)^(1<<j)
    return {(p^d,v) for p,v in P}==P and {(p,v^d) for p,v in P}==P
def noK(P):
    return not any(pure(P,i,j) for i,j in combinations(range(6),2))

def brute(T,m):
    """Independent enumerate cuts at actual occurrences, including stem."""
    ed=[];forced={}
    def go(t,k):
        if isinstance(t,int):forced[k]=(m>>t)&1
        else:
            for i,c in enumerate(t):
                ch=k+(i,);ed.append((k,ch));go(c,ch)
    go(T,())
    nodes=sorted({v for e in ed for v in e}|{()})
    free=[v for v in nodes if v not in forced]
    best=[999,999]
    for vals in product(range(2),repeat=len(free)):
        a=forced|dict(zip(free,vals))
        s=sum(a[u]!=a[v] for u,v in ed)
        for p in range(2):
            best[p]=min(best[p],s+(p!=a[()]))
    return tuple(min(4,b) for b in best)

actuals=[mk(m,0) for m in range(1,64)]+[mk(rng.randrange(1,64),rng.randrange(5)) for _ in range(130)]
base_cuts=0
for T in actuals:
    got=0
    for p,q in F(T):got|=p|q
    assert got==S(T)
for T in rng.sample(actuals,33):
    for m in range(1,32):
        assert C(T,m)==brute(T,m)
        base_cuts+=1

cut_pairs=[(a,b) for a,b in product(range(5),repeat=2) if abs(a-b)<=1]
for c,s in product(cut_pairs,repeat=2):
    p=update(c,s)
    assert all(x<=y for x,y in zip(c,p)) and p in cut_pairs
for c in cut_pairs:
    for s in ((0,1),(1,0)):
        p=update(update(c,s),s)
        assert update(p,s)==p

nonmono_equal=0;nonmono_periods=0
for k in range(320):
    t=rng.choice(actuals);u=rng.choice(actuals)
    root=(t,u);P,h,a=summary(t);Q,g,b=summary(root)
    assert len(P)<=len(Q) and h&~g==0 and all(x<=y for p,q in zip(a,b) for x,y in zip(p,q))
    if len(P)==len(Q) and S(u).bit_count()>1:
        nonmono_equal+=1
        for i,j in combinations(positions(S(u)),2):
            assert pure(Q,i,j)
            nonmono_periods+=1

different=0;safe=0;nok=0;unchanged_mono=0;changed_witness=None;changed_any=None;max_valid_mono=0
for t in actuals:
    P=F(t)
    for i in range(6):
        u=(t,i)
        if len(F(u))!=len(P):continue
        assert F(u)==P and S(u)==S(t)
        unchanged_mono+=1
        if changed_any is None:
            for z in range(1,32):
                if C(t,z)!=C(u,z):
                    changed_any=(t,i,z,C(t,z),C(u,z),len(P),noK(P))
                    break
        for j in range(6):
            v=(u,j)
            if j!=i and len(F(v))==len(P):
                different+=1
                assert pure(F(u),i,j)
        w=(v0:=(u,i),i);x=(w,i)
        if len(F(x))!=len(P):continue
        # Four equal forks at one mark: compare positions two and four.
        assert summary(v0)==summary(x)
        safe+=1
        if noK(P):nok+=1
        if changed_witness is None and noK(P) and S(t)==S(v0) and F(v0)==P:
            for z in range(1,32):
                if C(t,z)!=C(v0,z):
                    changed_witness=(t,i,z,C(t,z),C(v0,z),len(P))
                    break
        Anc=rng.choice(actuals);Opp=rng.choice(actuals)
        big=(x,Anc);small=(v0,Anc)
        assert summary(big)==summary(small)
        assert bool(F(big)&F(Opp))==bool(F(small)&F(Opp))
        for z in range(1,32):
            a,b=C(big,z);c,d=C(Opp,z);e,f=C(small,z)
            assert min(4,a+c,b+d)==min(4,e+c,f+d)
        max_valid_mono=max(max_valid_mono,len(P))
assert changed_any is not None

print("literal paired cuts by independent assignments",base_cuts)
print("exact nonmono plateau cases / forced periods",nonmono_equal,nonmono_periods)
print("distinct consecutive mono equalities with forced pure period",different)
print("exact nested replacements, all 31 caps and support",safe,"pure-period-free initial",nok)
print("equal mono forks with identical literal profiles and supports",unchanged_mono)
print("same-colour/same-support cap-loss witness",repr(changed_any))
print("K-free two-step cap-loss witness in sampled controls",repr(changed_witness))
