from fractions import Fraction as Q
from collections import Counter
from random import Random
from itertools import combinations

a=Q(44018350940988,10**14); b=1-a; n=1-a/2
assert 0<b-a and 3*a<1+a and 5* (b-a)>b
assert 0<2*b-3*a/2<n
assert n+a+2*b/3>1+a
assert n+3*a/2==1+a
assert (n-(b-a/2))==a
print('rational hash, output-saturation, and FSMM inequalities PASS')
rng=Random(169)
k=0
for _ in range(800):
    h=rng.randrange(4,10); N=rng.randrange(4,14); B=rng.randrange(2,5)
    A=[set(rng.choices(range(h),k=B)) for x in range(N)]
    L=[set(rng.choices(range(N),k=B)) for x in range(N)]
    D=[{v for v in range(h) if rng.randrange(3)==0} for y in range(N)]
    S=[set().union(*(D[y] for y in nbr)) for nbr in L]
    E={(u,v) for u in range(h) for v in range(h) if rng.randrange(3)==0}
    for _ in range(10):
        R=[x for x in range(N) if rng.randrange(2)]
        ptr=Counter((u,v) for x in R for u in A[x] for v in S[x])
        col=Counter(u for x in R for u in A[x])
        assert sum(ptr.values())==sum(len(A[x])*len(S[x]) for x in R)
        p2=sum(x*(x-1)//2 for x in ptr.values())
        assert p2==sum(len(A[x]&A[y])*len(S[x]&S[y]) for x,y in combinations(R,2))
        mask=sum(ptr[e] for e in E)
        assert mask==sum((u,v) in E for x in R for u in A[x] for v in S[x])
        assert sum(t*t for t in ptr.values())*len(ptr)>=sum(ptr.values())**2
        q={(u,v) for u,v in E if any(u in A[x] for x in R) and any(v in S[x] for x in R)}
        assert (set(ptr)&E)<=q
        k+=1
print(k,'literal bucket support, masked witnesses and collision identities PASS')
