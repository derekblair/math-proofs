#!/usr/bin/env python3
from itertools import product
from random import Random
import json

rng=Random(11538015756)
A,B,C=1,2,3
L=(0,B,A,C)
R=(0,C,A,B)
tau=(0,A,C,B)
even={q for q in range(64) if q.bit_count()%2==0}
odd=set(range(64))-even
normalized=set(product(even,odd))
zero_total=set(product(even,even))

def linear(p,q):return p[0]^q[0],p[1]^q[1]
def recode(w,m):
    p,v=w
    if m==L:return v,p
    if m==R:return v,p^v
    if m==tau:return p,p^v
    raise ValueError
def actual_fork(P,Q):
    z={linear(recode(p,L),recode(q,R)) for p,q in product(P,Q)}
    return z|{recode(w,tau) for w in z}
def tree(xs):
    if len(xs)==1:return {(0,1<<xs[0])}
    j=rng.randrange(1,len(xs))
    return actual_fork(tree(xs[:j]),tree(xs[j:]))
def rooted(mask):
    xs=[i for i in range(6) if mask>>i&1]
    xs+=rng.choices(xs,k=rng.randrange(4))
    rng.shuffle(xs)
    return tree(xs)

def newspan(W,d):return W|{v^d for v in W}
def plan_general(flags,targets=None):
    """Backward dynamic exact witness, preserving only forbidden and counts."""
    states={(A,0,0):()}
    for flag in reversed(flags):
        next={}
        for (f,a,b),path in states.items():
            for d in (A,B,C):
                if d==f:continue
                u=a+int(bool(flag) and d==A)
                v=b+int(bool(flag) and d==B)
                if flag and (d==C or u>targets[0] or v>targets[1]):continue
                next.setdefault((f^d,u,v),path+(d,))
        states=next
    all0=[path for (f,a,b),path in states.items() if (a,b)==targets]
    return None if not all0 else tuple(reversed(all0[0]))

def simple_ten(flags):
    """A constant chosen direction stays available; switch exactly once."""
    H=(0,A,B,C)
    chosen=0;d=None;all0=[]
    for f in reversed(flags):
        w=[H[C],H[B]]
        if d is None or (f and chosen==5):
            d=next(e for e in w if e!=d)
        assert d in w
        mode=w.index(d)
        H=tuple(H[e] for e in (L,R)[mode])
        all0.append(d)
        if f:chosen+=1
    return tuple(reversed(all0))

def modes(dirs):
    H=(0,A,B,C);out=[]
    for d in reversed(dirs):
        v=[H[C],H[B]]
        assert d in v
        mode=v.index(d)
        H=tuple(H[e] for e in (L,R)[mode])
        out.append(mode)
    return list(reversed(out))

def cube(flags,root,opponent=None):
    D=simple_ten(flags) if opponent is None else plan_general(flags,(4,5))
    assert D is not None
    M=modes(D)
    S={}
    Q0=None
    if opponent is not None:
        q=next(q for q in sorted(opponent) if q[0])
        Q0={q,recode(q,tau)}
        S[A]={0,q[0]}
    P={root}
    for flag,d,b in zip(flags,D,M):
        Q=rooted(63 if flag else rng.randrange(1,64))
        if flag:
            W=S.setdefault(d,{0})
            q=next(z for z in sorted(Q) if z[0] not in W)
            Q={q,recode(q,tau)}
            S[d]=newspan(W,q[0])
        else:
            Q={min(Q)}
        P={linear(recode(p,(L,R)[b]),recode(q,(R,L)[b])) for p,q in product(P,Q)}
    assert sorted(map(len,S.values()))==[32,32]
    if opponent is None:
        assert P==normalized
    else:
        assert len(P)==512 and P<=normalized
        assert {linear(x,y) for x,y in product(P,Q0)}==zero_total
        assert P&Q0

def st(q,d):
    U={(i//5,i%5) for i in range(15) if q>>i&1}
    if d:U={(b,k) for a,k in U for b in range(3) if b!=a}
    V={(3-a-b,k+int(b==0)) for a,k in U for b in (0,1) if a!=b and k+(b==0)<=4}
    return sum(1<<(a*5+k) for a,k in V)
if __name__ == "__main__":
    with open("tables.json") as f:levels=json.load(f)
    assert levels[0]==[1]
    for a,b in zip(levels,levels[1:]):assert b==sorted({st(q,x) for q in a for x in (False,True)})
    assert all(any(q>>(5*a+4)&1 for a in range(3)) for q in levels[-1])

    for G in product(range(2),repeat=9):
        flags=list(reversed([f for g in G for f in (False,)*g+(True,)]))
        assert plan_general(flags,(4,5)) is not None
    print("nine-arm binary gap patterns",512,"certified level sizes",[len(a) for a in levels])

    for good in (10,9):
        for _ in range(64):
            flags=[True]*good+[False]*rng.randrange(18)
            rng.shuffle(flags)
            root=(rng.choice(sorted(even)),rng.choice(sorted(odd)))
            if good==10:
                cube(flags,root)
            else:
                P=rooted(rng.choice([k for k in range(1,64) if k.bit_count()>=2]))
                cube(flags,root,P)
    print("literal fixed-orientation affine cubes",64,"saturation and",64,"opponent-contact products")
