#!/usr/bin/env python3
from itertools import product
from random import Random
from collections import Counter

n=6
rng=Random(814129113)
even={z for z in range(64) if z.bit_count()%2==0}
odd=set(range(64))-even
whole=set(product(even,odd))
def raw(P,Q):
    return {(v^s,p^t^s) for (p,v),(t,s) in product(P,Q)}
def fork(P,Q):
    if len(P)==len(whole):return whole
    Z=raw(P,Q)
    return Z|{(p,p^v) for p,v in Z}
def tree(x):
    if len(x)==1:return (1<<x[0],{(0,1<<x[0])},None)
    i=rng.randrange(1,len(x))
    a,P,_=tree(x[:i]);b,Q,_=tree(x[i:])
    return (a|b,fork(P,Q),(a,b))
def mk(mask):
    x=[i for i in range(n) if mask>>i&1]
    x+=rng.choices(x,k=rng.randrange(4))
    rng.shuffle(x)
    return tree(x)
def translations(Q,i):return {p[i] for p in Q}
def diff(V):return {x^y for x,y in product(V,V)}
def span(D):
    S={0}
    for d in D:
        if d not in S:S|={x^d for x in S}
    return S
def selector(factors):
    states={frozenset({0})}
    for D in factors:
        states=states|{S|frozenset(x^d for x in S) for S in states for d in D-S}
    return max(map(len,states)).bit_length()-1
def parts(n):
    if not n:yield ()
    else:
        for a in parts(n-1):
            for j in range(max(a,default=-1)+2):yield a+(j,)
part=[[sum(1<<i for i,b in enumerate(p) if b==j) for j in range(max(p)+1)] for p in parts(n)]
def score(factors):
    return min(n-len(pi)+sum(any(sum(bool(b&c) for c in pi)>1 for b in f) for f in factors) for pi in part)
def blocker(m):
    a,P,_=mk(m);b,Q,_=mk(63^m)
    return 63,fork(P,Q),(a,b)
def line(h,a):
    return {(p,a) for p in even} if h else {(a,v) for v in odd}
def seed(h,A):
    P=set().union(*(line(h,a) for a in A))
    return P|{(p,p^v) for p,v in P}

cache={i:[mk(i) for _ in range(3)] for i in range(1,64)}
opp=list(cache[63])+[blocker(m) for m in range(1,63) if m&1]
counts=Counter()
direct=0
for trial in range(252):
    a,P,root=rng.choice(opp)
    sl=[rng.randrange(1,64) for _ in range(trial%9)]
    Q=[rng.choice(cache[k]) for k in sl]
    is_H=bool(trial%2)
    block=(a,) if is_H else root
    assert block is not None
    D0=diff(translations(P,int(is_H)))
    assert span(D0)==span({u for u in even if any(u&~b==0 for b in block)})
    F=[diff(translations(Pi,1)) for s,Pi,b in Q]
    rank=selector(F+[D0])
    assert rank==score([(s,) for s,Pi,b in Q]+[block])
    counts[rank]+=1
    if rank==5 and direct<44:
        H0=is_H^(len(Q)%2!=0)
        W=seed(H0,[1 if H0 else 0])
        for s,Y,b in Q:W=fork(W,Y)
        assert W & P
        direct+=1

reg=Counter()
for steps,anchors in ((4,1),(3,2)):
    for is_H in (False,True):
        for i in range(32):
            _,P,b=rng.choice(opp)
            assert b is not None
            Q=[rng.choice(cache[63]) for _ in range(steps)]
            H0=is_H^(steps%2!=0)
            A=rng.sample(sorted(odd if H0 else even),anchors)
            factors=[diff(translations(Y,1)) for s,Y,b0 in Q]+[diff(translations(P,int(is_H))),diff(set(A))]
            assert selector(factors)==5
            W=seed(H0,A)
            for s,Y,b0 in Q:W=fork(W,Y)
            assert W & P
            reg[steps,anchors,is_H]+=1

# Wrongly treating the two blocks of one high projection as two freely
# selectable profile factors would certify five choices here, but the
# actual compound factor allows one difference and yields only rank 4.
_,P,b=blocker(7)
off=[diff(translations(cache[63][i][1],1)) for i in range(3)]
assert selector(off+[diff(translations(P,0))])==4
assert score([(63,)]*3+[(7,56)])==4
assert score([(63,)]*3+[(7,),(56,)])==5
print("compound support rank vs exact actual differences",252,dict(sorted(counts.items())))
print("full physical paths under rank criterion",direct,"branch-depth corollary controls",sum(reg.values()))
print("compound high counted once: exact rank 4, incorrect split count 5")
