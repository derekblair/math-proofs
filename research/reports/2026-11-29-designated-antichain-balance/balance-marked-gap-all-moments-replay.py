"""Exact arithmetic replay for the r=2 marked-gap inequalities."""
from itertools import combinations, permutations
from functools import lru_cache
from random import Random
from math import isqrt
rng=Random(90297261)
def fixture(t,ds,ns,us):
    T=list(range(t));D=list(range(t,t+ds));N=list(range(t+ds,t+ds+ns));U=list(range(t+ds+ns,t+ds+ns+us))
    q=t+ds+ns+us
    obs={v:frozenset(rng.sample(T,rng.randrange(3))) for v in D+U}
    pre=[0]*q
    def ad(x,y):pre[y]|=1<<x
    for x in D:
        for y in U:ad(x,y)
    for v in N:
        for x in D:
            if rng.randrange(2):ad(x,v)
        for y in U:
            if rng.randrange(2):ad(v,y)
    for xs,dir_ in [(D,True),(U,False),(N,None)]:
        for x,y in combinations(xs,2):
            if rng.randrange(3):continue
            if dir_ is None or (obs[x]<=obs[y] if dir_ else obs[y]<=obs[x]):ad(x,y)
    return T,D,N,U,obs,pre

def run(F):
    T,D,N,U,obs,pre=F;n=len(pre);t=len(T);full=(1<<n)-1
    @lru_cache(None)
    def count(E,k,l,i=-1):
        cut=pre.copy()
        for a,b in zip(T,T[1:]):cut[b]|=1<<a
        for x in D:
            step=2 if x in E else 1 if i in obs[x] else 0
            cut[T[step]]|=1<<x
        for x in U:
            step=t-1 if l not in obs[x] else t-3 if k in obs[x] else t-2
            cut[x]|=1<<T[step]
        @lru_cache(None)
        def V(m):
            if m==full:return 1
            return sum(V(m|1<<v) for v in range(n)
                       if not(m>>v&1) and not(cut[v]&~m))
        return V(0)
    tests=[0]*4
    for k,l in rng.sample(list(permutations(T,2)),4):
        valid=[v for v in T if v not in (k,l)]
        Z=[frozenset(x for x in D if i in obs[x]) for i in valid]
        C=count(frozenset(),k,l)
        pair_gaps=[]
        for i,j in combinations(range(len(Z)),2):
            pair_gaps.append(Z[i]&Z[j])
        for I,H in combinations(pair_gaps,2):
            assert not (I&H)
            A,E=count(I,k,l),count(H,k,l)
            d=A*E-C*(A+E)
            assert d<=0 or 4*C*C*A*E>=d*d
            tests[0]+=1
        for a,b,c in combinations(Z,3):
            assert not(a&b&c)
            M=10**12
            x=[count(z,k,l) for z in (a,b,c)]
            assert sum(isqrt(C*M*M//v) for v in x)>=M
            tests[1]+=1
        assert sum(count(x,k,l)>4*C for x in pair_gaps)<=1
        tests[2]+=1
        large=0
        for i,X in enumerate(Z):
            assert max(count(X&Y,k,l,valid[i]) for j,Y in enumerate(Z) if i!=j)<=count(X,k,l)
            large+=any(count(X&Y,k,l,valid[i])>9*C for j,Y in enumerate(Z) if i!=j)
        assert large<=2
        tests[3]+=1
    return tests

if __name__=='__main__':
    checks=[0]*4
    for h in range(80):
        f=fixture(6+h%4,1+rng.randrange(4),rng.randrange(3),1+rng.randrange(4))
        checks=[a+b for a,b in zip(checks,run(f))]
    print("80 fixtures: pair harmonic, triple harmonic, heavy pair, heavy first:",*checks)
