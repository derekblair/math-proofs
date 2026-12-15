from fractions import Fraction as Q
from itertools import product
from functools import lru_cache
from random import Random

def ceildiv(a,b): return (a+b-1)//b

@lru_cache(None)
def masks(n,b):
    return tuple(m for m in range(1<<n) if m.bit_count()<=b)

@lru_cache(None)
def successes(n,b,A):
    return tuple(A&~m for m in masks(n,b) if m&~A==0)

@lru_cache(None)
def exact_oldest(n,b,order,steps,seen=0):
    if not steps: return seen.bit_count()
    A=sum(1<<x for x in order[:steps[0]])
    ans=n
    for ok in successes(n,b,A):
        new=tuple(x for x in order if not ((ok>>x)&1))+tuple(x for x in order if (ok>>x)&1)
        ans=min(ans,exact_oldest(n,b,new,steps[1:],seen|ok))
    return ans

@lru_cache(None)
def exact_silent(n,b,order,steps,seen=0):
    A=sum(1<<x for x in order[:steps[0]])
    if len(steps)==1: return (seen|A).bit_count()
    ans=n
    for ok in successes(n,b,A):
        new=tuple(x for x in order if not ((ok>>x)&1))+tuple(x for x in order if (ok>>x)&1)
        ans=min(ans,exact_silent(n,b,new,steps[1:],seen|ok))
    return ans

def check_oldest():
    ct=0
    for n,h in ((2,5),(3,4),(4,4),(5,3)):
        for b in range(n):
            for steps in product(range(n+1),repeat=h):
                got=exact_oldest(n,b,tuple(range(n)),steps)
                bal=min(n-b,sum(max(0,a-b) for a in steps))
                assert got==bal,(n,b,steps,got,bal)
                assert exact_silent(n,b,tuple(range(n)),steps)==min(n,min(n-b,sum(max(0,a-b) for a in steps[:-1]))+steps[-1])
                ct+=1
        exact_oldest.cache_clear()
        exact_silent.cache_clear()
    return ct

@lru_cache(None)
def step(n,f,belief,ok):
    return frozenset((s&~ok)|c for s in belief for c in masks(n,f))

@lru_cache(None)
def exact_finite(n,q,f,b,E,belief=frozenset({0})):
    if not E: return 0
    best=float('inf')
    for A in range(1<<n):
        cost=A.bit_count()
        if cost>=best: continue
        worst=0
        for ok in successes(n,b,A):
            new=step(n,f,belief,ok)
            if any(x.bit_count()>q for x in new):
                worst=float('inf')
                break
            worst=max(worst,exact_finite(n,q,f,b,E-1,new))
            if cost+worst>=best: break
        best=min(best,cost+worst)
    return best

def finite_formula(n,q,f,b,E):
    if f==0: return 0
    if f>q: return float('inf') if E else 0
    H=q//f
    U=max(0,E-H)
    if not U: return 0
    B=(q-b)//f
    if B<=0: return float('inf')
    return f*U+(n-q+b)*ceildiv(U,B)

def check_finite():
    ct=0
    for n,maxe in ((2,6),(3,6),(4,6),(5,4)):
        for q in range(n):
            for f in range(min(n,3)+1):
                for b in range(n):
                    for E in range(maxe+1):
                        got=exact_finite(n,q,f,b,E)
                        opt=finite_formula(n,q,f,b,E)
                        assert got==opt,(n,q,f,b,E,got,opt)
                        ct+=1
        exact_finite.cache_clear()
        step.cache_clear()
    return ct

def candidates(n,q,f,b,p):
    if p<=b: return []
    return [(Q(n-q+f*h+b*ceildiv(n-q+f*h,p-b),h),h)
            for h in range(1,(q-b)//f+1) if n-q+f*h<=(p-b)*h]

def windows(n,q,f,b,batches,closed=False):
    h=len(batches)
    L=n-q+f*h
    rng=Random(681)
    for tactic in range(12):
        order=list(range(n))
        prev=[]
        for e in range(12*n):
            A=order[:batches[e%h]]
            if tactic==0:
                out=A[:b]        # chronically omit the oldest IDs
            elif tactic==1:
                out=A[-b:] if b else []
            else:
                out=rng.sample(A,rng.randrange(min(b,len(A))+1))
            succ=set(A)-set(out)
            order=[x for x in order if x not in succ]+[x for x in order if x in succ]
            prev.append(succ)
            if e+1>=h:
                age=set().union(*prev[-h:])
                if closed: age.update(out)
                assert len(age)>=L
            else:
                assert f*(e+1)<=q
    return 12

def fixture():
    n,q,f,b=64,39,4,1
    for p in range(1,8):
        assert not candidates(n,q,f,b,p)
    ct=0
    for p in range(8,65):
        val,h=min(candidates(n,q,f,b,p))
        assert h==9 and val==Q(61+ceildiv(61,p-b),9)
        k=ceildiv(61,p-b)
        residual=61
        sizes=[]
        for i in range(k):
            success=min(p-b,residual-(k-i-1))
            assert success>0
            residual-=success
            sizes.append(success+b)
        sizes += [0]*(h-len(sizes))
        assert residual==0 and max(sizes)<=p and Q(sum(sizes),h)==val
        ct+=windows(n,q,f,b,sizes)
    assert Q(70,9)<Q(60,7)
    assert min(candidates(6,5,1,1,5))==(Q(5,3),3)
    assert (Q(7,4),4) in candidates(6,5,1,1,5)
    assert [h for h in range(1,10) if 7*h+1>=25+4*h]==[8,9]
    assert all(6*h+1<25+4*h for h in range(1,10))
    assert min(Q(25+4*h-1+ceildiv(25+4*h-1,7),h) for h in [8,9])==Q(69,9)
    ct+=windows(n,q,f,b,[8]*6+[7]*3,closed=True)
    a=lambda count,hdr:count*hdr+63*64*48
    assert (a(490,2272),a(540,2272),a(483,2272))==(1306816,1420416,1290912)
    assert (a(490,1088),a(540,1088))==(726656,781056)
    return ct

if __name__=="__main__":
    print("exact oldest-policy omission fixtures:",check_oldest())
    print("finite-horizon all-feedback minimax controls:",check_finite())
    print("64-receiver phased histories across all feasible peaks:",fixture())
    print("PASS receipt-feedback exact frontier and matched accounting")
