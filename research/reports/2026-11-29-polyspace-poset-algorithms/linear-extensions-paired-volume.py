"""Deterministic exact reference implementation; no memoization in production."""
from importlib.util import spec_from_file_location,module_from_spec
from itertools import combinations,product
from math import factorial,lcm
from pathlib import Path
from random import Random
from secrets import randbelow

_spec=spec_from_file_location("volume",Path(__file__).with_name("linear-extensions-volume.py"))
_old=module_from_spec(_spec);_spec.loader.exec_module(_old)
Poset,bits=_old.Poset,_old.bits

def residual_components(P,M):
    paired={x for e in M for x in e}
    units=list(M)+[(x,) for x in range(P.n) if x not in paired]
    active=set()
    r=0
    for i,j in combinations(range(len(units)),2):
        if i in active or j in active:
            continue
        if any(((P.pred[x]|P.succ[x])>>y)&1 for x in units[i] for y in units[j]):
            active.update((i,j));r+=1
    H=sum(1<<x for i in active for x in units[i])
    return r,H,tuple(c for i,c in enumerate(units) if i not in active)

def paired_count(P,H,C):
    n=P.n
    D=lcm(*range(1,n+1))
    assert H|sum(1<<x for c in C for x in c)==P.full
    def lower(x):return (False,P.pred[x]&H)
    def upper(x):return (True,P.succ[x]&H)
    def opts(c):
        a=c[0]; L,U=lower(a),upper(a)
        if len(c)==1:return ((2,(U,),None),(-2,(L,),None))
        b=c[1]; l,u=lower(b),upper(b)
        assert P.pred[b]>>a&1
        g0=(U[1],l[1],False);g1=(U[1],l[1],True)
        return ((2,(U,u),None),(-2,(L,u),None),(2,(L,l),None),
                (-2,(U,l),g0),(-1,(U,U),g1),(-1,(l,l),g1))
    total=0
    for terms in product(*(opts(c) for c in C)):
        coef=1;factors=[];gates=[]
        for s,fs,g in terms:
            if (False,0) in fs or (g is not None and (not g[0] or not g[1]) and not g[2]):
                coef=0;break
            coef*=s
            factors.extend(f for f in fs if f[1])
            if g is not None and g[0] and g[1]:gates.append(g)
        if not coef:continue
        def rec(S,T):
            free=T^S;k=free.bit_count()
            if k==0:return 1
            if k==1:
                for up,lo,want in gates:
                    if (T&up) and not (S&up) and (not bool(lo&~S))!=want:
                        return 0
                c=sum(bool(T&mask) if up else not bool(mask&~T) for up,mask in factors)
                z=T.bit_count()+c
                assert 1<=z<=n and D%z==0
                return D//z
            out=0
            for I in P.ideal_masks(free,k//2,P.pred,P.succ):
                J=S|I
                a=rec(S,J)
                if a:out+=a*rec(J,T)
            return out
        total+=coef*rec(0,H)
    value,rem=divmod(total*factorial(n),2**len(C)*D**H.bit_count())
    assert rem==0 and value>0
    return value

def count(P,trace=None):
    M=_old.maximum_matching(P);m=len(M);n=P.n
    if 37*m<=8*n:
        if trace is not None:trace.append("unmatched")
        return _old.volume_count(P,M)
    r,H,C=residual_components(P,M)
    if 3000*r<=239*n-480*m:
        if trace is not None:trace.append("paired")
        return paired_count(P,H,C)
    if trace is not None:trace.append("ideals")
    return P.exact()

def rank(P,sequence):
    x=tuple(sequence)
    if len(x)!=P.n or set(x)!=set(range(P.n)):raise ValueError("not a permutation")
    S=P.full;ans=0
    for v in x:
        if P.pred[v]&S:raise ValueError("not a linear extension")
        for u in bits(S):
            if u>=v:break
            if not(P.pred[u]&S):ans+=count(_old.induced(P,S^(1<<u)))
        S^=1<<v
    return ans

def unrank(P,k):
    if k<0 or k>=count(P):raise ValueError("rank out of range")
    S=P.full;out=[]
    while S:
        for v in bits(S):
            if P.pred[v]&S:continue
            T=S^(1<<v);w=count(_old.induced(P,T))
            if k<w:out.append(v);S=T;break
            k-=w
    return tuple(out)

def uniform(P):
    return unrank(P,randbelow(count(P)))

def test():
    branches=[];fixtures=roundtrips=0;R=Random(279)
    special=[Poset(12,[(0,1),(2,3),(4,5)]),Poset(8,[(i,i+1) for i in range(7)]),Poset(8,[])]
    for n in range(8):
        E=list(combinations(range(n),2))
        for mask in (range(1<<len(E)) if n<=5 else (R.randrange(1<<len(E)) for _ in range(80))):
            special.append(Poset(n,[e for i,e in enumerate(E) if mask>>i&1]))
    for P in special:
        want=_old._prev.oracle(P)(P.full)
        M=_old.maximum_matching(P)
        r,H,C=residual_components(P,M)
        assert paired_count(P,H,C)==want==count(P,branches)
        fixtures+=1
        if P.n<=8 and R.randrange(15)==0:
            for k in (0,want//2,want-1):
                assert rank(P,unrank(P,k))==k
                roundtrips+=1
    assert set(branches)=={"unmatched","paired","ideals"}, branches
    print(fixtures,"exact midpoint count / oracle fixtures",roundtrips,"rank round trips",
          {s:branches.count(s) for s in set(branches)})
if __name__=="__main__":test()
