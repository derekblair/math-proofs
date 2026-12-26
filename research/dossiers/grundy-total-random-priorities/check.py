from fractions import Fraction as F
from itertools import combinations, product
from functools import lru_cache
from math import factorial
import random

def transpose(rows, b):
    return [sum(1<<i for i,r in enumerate(rows) if r>>j&1) for j in range(b)]

def exact(rows, other):
    n=len(rows)
    opp=transpose(rows,other)
    assert all(rows) and all(opp)
    assert all((x&y).bit_count()<=1 for x,y in combinations(rows,2))
    degs=[r.bit_count() for r in opp]
    expected=F(0)
    for r in rows:
        ns=[degs[j]-1 for j in range(other) if r>>j&1]
        no=F(0)
        for mask in range(1<<len(ns)):
            s=sum(ns[i] for i in range(len(ns)) if mask>>i&1)
            no+=F((-1)**mask.bit_count(),s+1)
        expected+=1-no
    full=(1<<n)-1
    # Sum retained counts over all permutations of each selected prefix.
    covered=[0]*(1<<n)
    totals=[0]*(1<<n)
    for mask in range(1,1<<n):
        low=mask&-mask
        covered[mask]=covered[mask^low]|rows[low.bit_length()-1]
        z=mask
        while z:
            low=z&-z; prior=mask^low; i=low.bit_length()-1
            totals[mask]+=totals[prior]+(factorial(prior.bit_count()) if rows[i]&~covered[prior] else 0)
            z^=low
    assert expected==F(totals[full],factorial(n))
    return expected,(1<<n)
R=random.Random(3742026)
cases=states=0
for _ in range(600):
    a=R.randrange(2,9); b=R.randrange(2,9)
    rows=[0]*a
    edges=list(product(range(a),range(b)));R.shuffle(edges)
    for i,j in edges:
        bit=1<<j
        if R.random()<.55 and all((rows[k]&(rows[i]|bit)).bit_count()<=1 for k in range(a) if k!=i):
            rows[i]|=bit
    opp=transpose(rows,b)
    if not all(rows) or not all(opp): continue
    for left,right in ((rows,b),(opp,a)):
        _,count=exact(left,right); cases+=1;states+=count
print(f"irregular side_checks={cases} subset_DP_states={states}")
for q in (2,3):
    reps=[(1,a,b) for a,b in product(range(q),repeat=2)]
    reps += [(0,1,a) for a in range(q)]+[(0,0,1)]
    rows=[sum(1<<j for j,y in enumerate(reps) if sum(xi*yi for xi,yi in zip(x,y))%q==0) for x in reps]
    ans,count=exact(rows,len(rows)); d=q+1; prod=F(1)
    for i in range(1,d+1): prod*=F(i*(d-1),i*(d-1)+1)
    assert ans==len(rows)*(1-prod)
    print(f"PG(2,{q}) d={d} retention={ans/len(rows)} exact_expected_side={ans} subset_DP_states={count}")
for d in range(2,101):
    prod=F(1)
    for i in range(1,d+1): prod*=F(i*(d-1),i*(d-1)+1)
    integral=sum((F((-1)**k * __import__('math').comb(d,k),1+(d-1)*k) for k in range(d+1)),F(0))
    assert prod==integral
print("beta product identities d=2..100: PASS")
