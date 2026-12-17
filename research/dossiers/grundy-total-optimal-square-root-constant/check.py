from itertools import combinations,product
from functools import lru_cache
from fractions import Fraction as F
from math import comb
import random

def trans(rows,b):
    return [sum(1<<i for i,r in enumerate(rows) if r>>j&1) for j in range(b)]

def rank(rows):
    @lru_cache(None)
    def f(cov):
        return max((1+f(cov|r) for r in rows if r&~cov),default=0)
    return f(0)

def retain(r,opp):
    ds=[opp[j].bit_count()-1 for j in range(len(opp)) if r>>j&1]
    return 1-sum((F((-1)**mask.bit_count(),1+sum(ds[i] for i in range(len(ds)) if mask>>i&1))
                  for mask in range(1<<len(ds))),F(0))

def union(a,b):
    rows1,n1=a;rows2,n2=b
    return rows1+[r<<n1 for r in rows2],n1+n2

def subdiv(t,edges):
    return [sum(1<<j for j,e in enumerate(edges) if i in e) for i in range(t)],len(edges)

def check(rows,b):
    a=len(rows);opp=trans(rows,b)
    assert min(r.bit_count() for r in rows+opp)>=2
    assert all((x&y).bit_count()<=1 for x,y in combinations(rows,2))
    r=rank(rows); assert rank(opp)==r and max(x.bit_count() for x in rows+opp)<=r
    pa=[retain(x,opp) for x in rows];pb=[retain(x,rows) for x in opp]
    assert sum(pa)<=r and sum(pb)<=r
    tested=both=0
    for D in range(2,r+1):
        AH={i for i,x in enumerate(rows) if x.bit_count()>=D};BH={i for i,x in enumerate(opp) if x.bit_count()>=D}
        AL={i for i,x in enumerate(rows) if i not in AH and all(j in BH for j in range(b) if x>>j&1)}
        BL={j for j,x in enumerate(opp) if j not in BH and all(i in AH for i in range(a) if x>>i&1)}
        badA={i for i,x in enumerate(rows) if any(j not in BH for j in range(b) if x>>j&1)}
        badB={j for j,x in enumerate(opp) if any(i not in AH for i in range(a) if x>>i&1)}
        assert len(badA)<=r*D and len(badB)<=r*D
        # For subgraph ranks, masked witness coordinates need not be compressed.
        mBL=sum(1<<j for j in BL);mAL=sum(1<<i for i in AL)
        r1=rank([rows[i]&mBL for i in AH])
        r2=rank([opp[j]&mAL for j in BH])
        assert r1+r2<=r
        assert len(BL)<=comb(r1+1,2) and len(AL)<=comb(r2+1,2)
        assert len(AL)+len(BL)<=comb(r+1,2)
        tested+=1;both+=bool(AL and BL)
    return tested,both

R=random.Random(3772026);cases=checks=both=0
for rep in range(200):
    t=R.randrange(3,7);base=[(i,(i+1)%t) for i in range(t)]
    base=[tuple(sorted(e)) for e in base];base+= [e for e in combinations(range(t),2) if e not in base and R.random()<.5]
    g=subdiv(t,base)
    if rep%3==0:
        h=subdiv(3,[(0,1),(1,2),(0,2)])
        g=union(g,(trans(*h),len(h[0])))
    if rep%5==0:
        g=(trans(*g),len(g[0]))
    n,k=check(*g);cases+=1;checks+=n;both+=k
for rep in range(400):
    a=R.randrange(3,9);b=R.randrange(3,9);rows=[0]*a
    es=list(product(range(a),range(b)));R.shuffle(es)
    for i,j in es:
        bit=1<<j
        if R.random()<.7 and all((rows[k]&(rows[i]|bit)).bit_count()<=1 for k in range(a) if k!=i): rows[i]|=bit
    if min(x.bit_count() for x in rows+trans(rows,b))<2:continue
    n,k=check(rows,b);cases+=1;checks+=n;both+=k
print(f"graphs={cases} threshold_checks={checks} both_good_nonempty={both} all PASS")
