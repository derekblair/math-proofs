from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import factorial, prod

def cut_flow_coeff(arcs, K, T):
    ans=0
    for mask in range(1<<len(arcs)):
        loads=[0]*K
        for a,(i,j,d) in enumerate(arcs):
            if mask>>a&1:
                for t in range(i-1,j-1):
                    loads[t]+=d
        if loads==[T]*K:
            ans+=(-1)**mask.bit_count()
    return ans

def dummy_counts(arcs,K,T,p):
    beta=[sum(d for i,j,d in arcs if j<=t) for t in range(1,K+1)]
    D=[p-T-1-beta[0]]+[p-1-(b-a) for a,b in zip(beta,beta[1:])]
    assert min(D)>=0
    return D

def count_ideals(arcs,K,D):
    # A labeled star with d-1 indistinguishable states for its symmetric leaves
    # d,...,2 counts down with multipliers d-1,...,1; the remaining root is distinct.
    @lru_cache(None)
    def f(a, ds, cs):
        if a==K and not any(cs):
            return 1
        total=0
        if a<K and ds[a]==0 and all(c==0 or j!=a+1 for c,(i,j,d) in zip(cs,arcs)):
            total+=f(a+1,ds,cs)
        for j in range(a,K):
            c=ds[j]
            if c:
                total+=c*f(a,ds[:j]+(c-1,)+ds[j+1:],cs)
        for b,(c,(i,j,d)) in enumerate(zip(cs,arcs)):
            if c>=2 or c==1 and i<=a:
                total+=max(1,c-1)*f(a,ds,cs[:b]+(c-1,)+cs[b+1:])
        return total
    value=f(0,tuple(D),tuple(d for i,j,d in arcs))
    count=f.cache_info().currsize
    f.cache_clear()
    return value,count

def selected_sum(arcs,K,T,p):
    D=dummy_counts(arcs,K,T,p)
    def den(mask,t):
        base=sum(d for i,j,d in arcs if j<=t)
        load=sum(d for a,(i,j,d) in enumerate(arcs) if mask>>a&1 and i<=t<j)
        return t+sum(D[:t])+base+load
    return sum(Fraction((-1)**mask.bit_count(),prod(den(mask,t) for t in range(1,K+1)))
               for mask in range(1<<len(arcs)))

def verify(arcs,K,T,p,direct=True):
    pwr=p**K
    D=dummy_counts(arcs,K,T,p)
    val=selected_sum(arcs,K,T,p)
    states=0
    if direct:
        count,states=count_ideals(arcs,K,D)
        numv=K+sum(D)+sum(d for i,j,d in arcs)
        assert Fraction(prod(d for i,j,d in arcs)*count,factorial(numv))==val
    norm=val*pwr*factorial(K)
    assert norm.denominator%p
    res=(norm.numerator*pow(norm.denominator,-1,p))%p
    assert res==cut_flow_coeff(arcs,K,T)%p
    print(arcs,K,T,p,'mod',res,'states',states,flush=True)
    return res

if __name__=='__main__':
    verify([(1,2,2),(2,3,2),(1,3,2)],2,2,11) # two flows opposite signs
    verify([(1,2,2),(2,3,2)],2,2,11) # positive selected path
    verify([(1,2,2),(2,3,1),(1,3,2)],2,2,11) # negative selected direct
    verify([(1,2,2),(1,2,2),(2,3,2)],2,2,11) # parallel options counted
    verify([],2,0,3) # zero arc baseline and prime selected as p>K
    verify([(1,2,1),(1,3,2),(2,3,1),(2,4,2),(3,4,1)],3,2,13,False)
    verify([(1,2,1),(2,3,1),(3,4,1)],3,1,7)
