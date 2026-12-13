"""Exact finite counts for actual two-exception endpoint inequalities.

The seeded instances are only replay; the continuum arguments are separate.
"""
from itertools import combinations, permutations
from functools import lru_cache
from fractions import Fraction
from random import Random
from math import factorial
rng=Random(7831029)
M9=[(0,1,4,5,8),(0,1,5,6,14),(0,1,6,7,12),(0,1,7,8,6),(0,2,7,8,13),
    (0,6,4,5,5),(1,2,6,8,13),(1,2,7,8,2),(1,6,4,5,1),(2,3,6,7,3),
    (2,3,7,8,11),(3,4,2,7,1),(3,4,2,8,5),(3,4,7,8,8),(4,5,2,3,7),(5,6,3,4,7)]
S9=[(0,1,4,5,6),(0,1,5,6,13),(0,1,6,7,5),(0,1,6,8,11),(0,2,7,8,11),
    (1,2,6,7,4),(1,2,7,8,5),(1,6,4,5,4),(2,3,7,8,13),(3,4,2,7,4),
    (3,4,7,8,6),(4,5,2,3,5),(5,6,3,4,5)]
def sign(left,right,i,j):
    a,b=[0 if x in left else 2 if x in right else 1 for x in (i,j)]
    return 1 if a<b or a==b!=1 else -1 if a>b else 0
for rows,tot,expected in [(M9,116,42),(S9,92,33)]:
    assert sum(w for *_,w in rows)==tot
    assert min(sum(w*sign((a,b),(c,d),i,j) for a,b,c,d,w in rows)
               for i,j in combinations(range(9),2))==expected
    assert Fraction(19,20)*Fraction(expected,tot)>Fraction(1,3)
assert len({(a,c,d) for a,b,c,d,w in S9})==len(S9)
assert len({(a,b,d) for a,b,c,d,w in S9})==len(S9)
b=Fraction(1,20*3024)
x,y=Fraction(19*6,20*116),Fraction(19*13,20*116)
assert x*y>b*b
assert (b+Fraction(19*4,20*92))**2>288*b*b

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
    def count(i,J,k,l):
        cut=pre.copy()
        for a,b in zip(T,T[1:]):cut[b]|=1<<a
        for x in D:
            step=0 if i not in obs[x] else 2 if any(j in obs[x] for j in J) else 1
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
    comparisons=reverse=large=0
    for k,l in rng.sample(list(permutations(T,2)),4):
        valid=[v for v in T if v not in (k,l)]
        C=count(-1,(),k,l)
        cap=[]
        for i in valid:
            base=count(i,(),k,l)
            ww={j:count(i,(j,),k,l) for j in valid if j!=i}
            cap.append(any(v>18*C for v in ww.values()))
            for j,a in ww.items():
                assert a*a*C<=4*(C+base)**2*count(j,(i,),k,l)
                reverse+=1
            for j,h in combinations(ww,2):
                v,w=ww[j],ww[h]
                assert (v-base)*(w-base)<base*base
                assert v*w<=base*(v+w)
                comparisons+=1
            z=list(ww)
            if len(z)>=3:
                I=tuple(sorted(z[:2]));H=tuple(sorted(z[2:]))
                assert (count(i,I,k,l)-base)*(count(i,H,k,l)-base)<base*base
                comparisons+=1
        assert sum(cap)<=2
        large+=1
    return comparisons,reverse,large

if __name__=="__main__":
    checks=[0,0,0]
    cases=150
    for h in range(cases):
        t=6+h%4;F=fixture(t,1+rng.randrange(3),rng.randrange(3),1+rng.randrange(3))
        checks=[a+b for a,b in zip(checks,run(F))]
    print("Actual fixtures, merged/second-slot comparisons, reverse inequalities, heavy-count checks:",cases,*checks)
    print("Witnesses: original breaks second-slot competition; sparse replacement passes local sparsity but breaks reverse-moment bound.")
