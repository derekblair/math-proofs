from itertools import permutations,combinations
from functools import cache
from collections import Counter
from math import factorial
from fractions import Fraction

# All unlabeled three-element anchor posets.
FORMS=((),((0,1),),((0,1),(0,2)),((0,2),(1,2)),((0,1),(1,2),(0,2)))

def signatures(A):
    return [(L,U) for L in range(8) for U in range(8) if not L&U
            and all((not L>>y&1 or L>>x&1) and (not U>>x&1 or U>>y&1) for x,y in A)
            and all((x,y) in A for x in range(3) if L>>x&1 for y in range(3) if U>>y&1)]

def family(A):
    sig=signatures(A)
    orders=[O for O in permutations(range(3)) if all(O.index(a)<O.index(b) for a,b in A)]
    systems=[]
    for O in orders:
        gap=[tuple(g for g in range(4) if all((O.index(x)<g if L>>x&1 else True)
                                             and (g<=O.index(x) if U>>x&1 else True)
                                             for x in range(3))) for L,U in sig]
        assert all(gap)
        systems.append((O,gap))
    return sig,systems

def polys(gap):
    # Sparse homogeneous polynomial in four gap variables.
    @cache
    def expand(S):
        if not S:return {(0,0,0,0):1}
        bit=S&-S
        loc=gap[bit.bit_length()-1]
        acc=Counter()
        for e,c in expand(S^bit).items():
            for g in loc:
                x=list(e);x[g]+=1
                acc[tuple(x)]+=c
        return acc
    return expand

fac=tuple(factorial(i) for i in range(20))
def weighted(poly, extra):
    total=0
    for (a,b,c,d),mult in poly.items():
        total+=mult*fac[a+extra[0]]*fac[b+extra[1]]*fac[c+extra[2]]*fac[d+extra[3]]
    return total

zero=(0,0,0,0)
def shift(*gaps):
    return tuple(gaps.count(i) for i in range(4))

def count_pair(S,a,b,seq):
    # Pair labels 0 through 2 are anchors, label i+3 is singleton i.
    total2=0
    for O,G,P,total in seq:
        if b<3:
            if O.index(a)<O.index(b):total2+=2*total
        elif a<3:
            for g in G[b-3]:
                if O.index(a)<g:total2+=2*weighted(P(S^(1<<(b-3))),shift(g))
        else:
            for i in G[a-3]:
                for j in G[b-3]:
                    if i<=j:total2+=(1 if i==j else 2)*weighted(P(S^(1<<(a-3))^(1<<(b-3))),shift(i,j))
    assert total2%2==0
    return total2//2

def check(A,min_remaining=12):
    sig,sys=family(A)
    p=[(O,G,polys(G)) for O,G in sys]
    certs=Counter(); worst=None; cases=0
    for mask in range(1<<len(sig)):
        if mask.bit_count()<min_remaining:continue
        seq=[(O,G,P,weighted(P(mask),zero)) for O,G,P in p]
        total=sum(t for *_,t in seq)
        assert total>0
        vs=[0,1,2]+[i+3 for i in range(len(sig)) if mask>>i&1]
        witness=None
        for a,b in combinations(vs,2):
            t=count_pair(mask,a,b,seq)
            if total<=3*t<=2*total:
                witness=(a,b)
                certs[witness]+=1
                strength=Fraction(min(t,total-t),total)
                worst=strength if worst is None else min(worst,strength)
                break
        if witness is None:
            # Treat an all-comparable order (unique extension) separately.
            assert total==1,(A,mask,total)
        cases+=1
    assert cases==sum(1 for S in range(1<<len(sig)) if S.bit_count()>=min_remaining)
    return len(sig),cases,sum(certs.values()),worst

if __name__=="__main__":
    for A in FORMS:
        print(A,check(A,0),flush=True)
