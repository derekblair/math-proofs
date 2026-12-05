#!/usr/bin/env python3
from itertools import product
from random import Random
from seedless_control import (simple_ten,modes,rooted,recode,linear,L,R,tau,
                              even,odd,normalized)

rng=Random(7991603)
def rankpick(Q):
    U={frozenset({0}):()}
    for i,P in enumerate(Q):
        D={x[0] for x in P};V=dict(U)
        for W,a in U.items():
            for d in D-W:
                B=W|frozenset(x^d for x in W)
                V.setdefault(B,a+((i,d),))
        U=V
    W=max(U,key=len)
    return U[W]
for j in range(64):
    blocks=[]
    for tag in range(2):
        P=list(range(6));rng.shuffle(P)
        U=[(1<<P[i])|(1<<rng.choice(P[:i])) for i in range(1,6)]
        for i in range(5):
            if rng.randrange(2):U[i]|=1<<rng.randrange(6)
        U += [1<<rng.randrange(6) for _ in range(rng.randrange(5))]
        rng.shuffle(U)
        blocks.append([rooted(m) for m in U])
    a,b=map(rankpick,blocks)
    assert len(a)==len(b)==5
    pick=dict(a+tuple((i+len(blocks[0]),d) for i,d in b))
    W=blocks[0]+blocks[1]
    D=simple_ten([i in pick for i in range(len(W))])
    M=modes(D)
    P={(rng.choice(sorted(even)),rng.choice(sorted(odd)))}
    for i,(Q,mode) in enumerate(zip(W,M)):
        if i in pick:
            p=next(x for x in sorted(Q) if x[0]==pick[i])
            Q={p,recode(p,tau)}
        else:
            Q={min(Q)}
        P={linear(recode(x,(L,R)[mode]),recode(y,(R,L)[mode])) for x,y in product(P,Q)}
    assert P==normalized
print("two rank-five support blocks, no full-support arms: exact full cubes",64)

def partitions(n):
    if n==0:yield ()
    else:
        for p in partitions(n-1):
            for i in range(max(p,default=-1)+2):yield p+(i,)
P=[[sum(1<<i for i,v in enumerate(w) if v==j) for j in range(max(w)+1)] for w in partitions(6)]
cross=[[int(sum(bool(m&b) for b in p)>1) for p in P] for m in range(64)]
def witness(row):
    a,i=min((6-len(p)+sum(cross[x][i] for x in row),i) for i,p in enumerate(P))
    return None if a==5 else i
def exceptions(xs,pi):
    return sum(cross[p][pi] for p in xs)
cnt=[0,0,0];worst=0
for trial in range(144):
    k=trial%19
    if trial%3==0:
        seq=[rng.choice((7,6,3,1,2,4,8,16,24,32,48,56)) for _ in range(k)]
    else:seq=[rng.randrange(1,64) for _ in range(k)]
    splits=[j for j in range(1,k) if witness(seq[:j]) is None and witness(seq[j:]) is None]
    if splits:cnt[0]+=1;continue
    x=witness(seq)
    if x is not None:
        e=exceptions(seq,x)
        assert e<=len(P[x])-2<=4
        cnt[1]+=1;worst=max(worst,e)
    else:
        j=next(j for j in range(1,k+1) if witness(seq[:j]) is None)
        a,b=witness(seq[:j-1]),witness(seq[j:])
        assert a is not None and b is not None
        e=1+exceptions(seq[:j-1],a)+exceptions(seq[j:],b)
        assert e<=9
        cnt[2]+=1;worst=max(worst,e)
print("support sequences classified",144,"two blocks / globally deficient / split deficient",cnt)
print("largest exceptional set in those controls",worst,"universal bound 9")
