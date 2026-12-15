from itertools import product
from functools import lru_cache
from math import comb, ceil
from fractions import Fraction as Q
from random import Random

@lru_cache(None)
def captures(n,f):
    return tuple(m for m in range(1<<n) if m.bit_count()<=f)

@lru_cache(None)
def outcomes(n,A,b):
    return tuple(A & ~m for m in captures(n,b) if m & ~A == 0)

@lru_cache(None)
def step(n,b,f,reachable,A):
    return frozenset((s&~OK)|c for s in reachable for OK in outcomes(n,A,b) for c in captures(n,f))

def suffix_bound(n,success,f):
    e=len(success);Y=0
    bounds=[n]
    for h in range(1,e+1):
        Y|=success[e-h]
        if h==e: Y=(1<<n)-1
        bounds.append(n-Y.bit_count()+f*h)
    return min(bounds)

def directly_reachable(n,b,f,plan):
    R=frozenset({0})
    for A in plan: R=step(n,b,f,R,A)
    return R

def test_small():
    ct=0; secondary=0
    for n,E in ((2,4),(3,4),(4,3)):
        for b in range(1,3):
            for f in range(1,n):
                for As in product(range(1<<n),repeat=E):
                    r=directly_reachable(n,b,f,As)
                    expected=0
                    for ss in product(*(outcomes(n,A,b) for A in As)):
                        expected=max(expected,suffix_bound(n,ss,f))
                        secondary+=1
                    assert max(m.bit_count() for m in r)==expected
                    ct+=1
    return ct,secondary

def peak_lower(n,q,f,b,p):
    if p<=b: return None
    return min((Q(n-q+f*h+b*ceil(Q(n-q+f*h,p-b)),h),h)
               for h in range(1,q//f+1) if n-q+f*h<=(p-b)*h)

def exact_period(n,b,h,L,p):
    k=ceil(Q(L,p-b))
    x=L
    sizes=[]
    for j in range(k):
        d=min(p-b,x-(k-j-1))
        sizes.append(d+b)
        x-=d
    assert x==0 and len(sizes)<=h and sum(sizes)<=n
    return sizes+[0]*(h-len(sizes))

def check_windows(n,q,f,b,sizes):
    h=len(sizes); L=n-q+f*h
    cursor=0;rows=[]
    for j in range(3*n+h):
        width=sizes[j%h]
        rows.append(sum(1<<((cursor+i)%n) for i in range(width)))
        cursor=(cursor+width)%n
        if j+1<h:
            assert f*(j+1)<=q
            continue
        win=rows[-h:]
        assert sum(x.bit_count() for x in win)==sum(sizes)
        U=0
        for x in win:
            assert not (U&x)
            U|=x
        assert sum(max(0,x.bit_count()-b) for x in win)>=L

def fixture():
    n,q,f,b=64,39,4,1
    assert [(h,7*h,25+4*h) for h in range(1,10) if 7*h>=25+4*h]==[(9,63,61)]
    # One covered four-set can be counted more than once; bound is still safe.
    assert 9*comb(8,2)*comb(62,2)==476532<comb(64,4)==635376
    check_windows(n,q,f,b,[9,9,9,9,8,8,8])
    assert peak_lower(n,q,f,b,9)==(Q(69,9),9)
    for p in range(22,65):
        rate,h=peak_lower(n,q,f,b,p)
        expect=Q(64 if p<=31 else 63 if p<=61 else 62,9)
        assert h==9 and rate==expect
        S=exact_period(n,b,h,61,p)
        assert max(S)<=p and Q(sum(S),h)==rate
        check_windows(n,q,f,b,S)
    assert (60*2272+7*64*48,7*64*(2272+48))==(157824,1039360)
    assert (60*1088+7*64*48,7*64*(1088+48))==(86784,508928)

def joint_blockers(recent, old):
    cosmos=set(range(64))
    members=[set(i for i,A in enumerate(recent) if x in A) for x in range(64)]
    bad=[x for x in cosmos if not members[x]]
    priv=[[x for x in A if members[x]=={i}] for i,A in enumerate(recent)]
    good={i for i,r in enumerate(priv) if r}
    pick=bad+[min(priv[i],key=lambda x:x in old) for i in good]
    exceptional=False
    if len(pick)<8:
        assert len(bad)==1 and len(good)==6
        extra=next(x for x in cosmos if len(members[x])>=2 and members[x].isdisjoint(good))
        pick.append(extra)
        exceptional=True
    U=set(sorted(pick,key=lambda x:x in old)[:8])
    W=set(sorted(U,key=lambda x:x in old)[:4])
    assert len(U)==8 and len(W)==4 and len(W&old)<=1
    assert all(len(U&A)<=1 for A in recent)
    successes=[]
    for A,force_out in [(old,W)]+[(A,U) for A in recent]:
        omit=A&force_out
        if not omit and A:
            omit={min(A)}
        assert len(omit)<=1
        successes.append(A-omit)
    assert len(set().union(*successes[-8:]))<=56
    assert len(set().union(*successes))<=60
    assert all(len(set().union(*successes[-h:]))<25+4*h for h in range(1,7))
    return exceptional

def joint_fixture():
    rng=Random(314)
    pk=list(range(64))
    c=0
    # No unused points, many unused points, and four old sets on the exceptional branch.
    baseline=[[set(range(8*j,8*j+8)) for j in range(8)],
              [set(range(6*j,6*j+6)) for j in range(8)],
              [set(range(9*j,9*j+9)) for j in range(6)]+[set(range(54,63))]*2]
    for i,recent in enumerate(baseline):
        for old in (set(range(9)),set(range(55,64)),set(),set(range(45,54))):
            assert joint_blockers(recent,old) == (i==2)
            c+=1
    for trial in range(5000):
        if trial%2:
            P=list(pk)
            rng.shuffle(P)
            recent=[set(P[8*j:8*j+8]+rng.sample(pk,trial%4==1)) for j in range(8)]
        else:
            recent=[set(rng.sample(pk,rng.randrange(4,10))) for _ in range(8)]
        joint_blockers(recent,set(rng.sample(pk,rng.randrange(0,10))))
        c+=1
    return c

if __name__=="__main__":
    a,b=test_small()
    print("all public fixed-plan/parameter fixtures:",a)
    print("explicit admissible success histories in cross-check:",b)
    fixture()
    print("explicit simultaneous 8-/9-window witness controls:",joint_fixture())
    print("PASS active omission peak/rate tradeoff, 43 exact large-peak cases")
