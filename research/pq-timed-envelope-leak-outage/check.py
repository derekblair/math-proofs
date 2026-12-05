from itertools import product,combinations
from collections import Counter
from random import Random

# Independent finite fault/leak checks: every outside-guard secret live
# at the recovery tick is caught by one of the two boundary times.
faultcases=0
for b,f,k in product(range(6),range(6),range(8)):
    # Number of safe live credential identities; exact recurrence for all
    # removal and leak subsets, evaluated by literal set intersection.
    U=set(range(k))
    forced=False
    for j in range(min(k,f)+1):
        for gone in combinations(U,j):
            for h in range(min(k,b)+1):
                for leak in combinations(U,h):
                    if U-set(gone)<=set(leak):forced=True
    assert forced==(k<b+f+1)
    faultcases+=1
rng=Random(0)

# Test decomposition by literal colorings on true interval multisets.
covercases=0
for _ in range(1200):
    m=rng.randint(1,6)
    A=tuple(sorted(rng.choices(range(4),k=2)))
    pts=range(A[0],A[1]+1)
    ints=[tuple(sorted(rng.choices(range(4),k=2))) for _ in range(m)]
    at=[tuple(k for k,(s,e) in enumerate(ints) if s<=t<=e) for t in pts]
    r=min(map(len,at))
    if r:
        assert any(all(len({C[k] for k in tick})==r for tick in at)
                   for tail in product(range(r),repeat=m-1) for C in [(0,*tail)])
        covercases+=1

# Literal all-subset cover reconstruction for a job. Reused memoized
# states are credential multiplicities local to the job, not formulas.
from functools import lru_cache
@lru_cache(None)
def cover_literal(t0,t1,reg,r):
    cover=[tuple(int(s<=t<=e) for t in range(t0,t1+1))
           for s,e in reg if t0<=s<=e<=t1]
    if len(cover)<r or any(sum(z)<r for z in zip(*cover)):return None
    for j in range(r,len(cover)+1):
        for chosen in combinations(cover,j):
            if all(sum(x)>=r for x in zip(*chosen)):return j
    return None

regcases=0
for n,r in [(1,1),(1,2),(2,1),(2,2)]:
    left=tuple(range(n))
    right=tuple(range(n,2*n))
    candidates=[(a,b) for a in range(2*n) for b in range(a,2*n)]
    jobs=list(product(left,right))
    optcap={}
    bypk={}
    for c in product(range(r+1),repeat=len(candidates)):
        m=sum(c)
        if m>r*n*n:continue
        regcases+=1
        ints=tuple(x for x,h in zip(candidates,c) for _ in range(h))
        pk=max(sum(a<=t<=b for a,b in ints) for t in range(2*n))
        w=0
        for a,b in jobs:
            local=tuple((s,e) for s,e in ints if a<=s<=e<=b)
            z=cover_literal(a,b,local,r)
            if z is None:break
            w+=z
        else:
            optcap[m]=min(w,optcap.get(m,w))
            bypk[m,pk]=min(w,bypk.get((m,pk),w))
    assert min(optcap)==r*(2*n-1)
    for m in range(r*(2*n-1),r*n*n+1):
        W=2*r*n*n-m
        assert min(w for q,w in optcap.items() if q<=m)==W
        assert min(p for (q,p),w in bypk.items() if q<=m and w==W)==m
    assert min(w for (q,p),w in bypk.items() if p==r)==r*n**3
    cover_literal.cache_clear()

# Tiny independent Shamir privacy and rank/recovery controls over F7.
sharecases=0
F=7
for b,f in product(range(3),range(3)):
    r=b+f+1
    evals=range(1,r+1)
    table={k:[tuple(sum(q*x**i for i,q in enumerate((k,*coef)))%F for x in evals)
              for coef in product(range(F),repeat=b)] for k in range(F)}
    for width in range(r+1):
        for S in combinations(range(r),width):
            rows=[Counter(tuple(y[i] for i in S) for y in table[k]) for k in range(F)]
            if width<=b:
                assert all(rows[0]==R for R in rows)
            else:
                assert all(not (set(rows[i])&set(rows[j])) for i in range(F) for j in range(i))
            sharecases+=1
print(faultcases,"subset fault/leak checks;", covercases,"literal colorable covers;",
      regcases,"exhaustive capped candidate registries;",sharecases,"threshold subtuples")
