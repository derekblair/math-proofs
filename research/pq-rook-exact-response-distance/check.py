"""Standalone finite geometric and algebraic controls."""
from itertools import chain, combinations_with_replacement, combinations
from math import prod
from random import Random

q=8
r=[sum(1<<(8*i+j) for j in range(8)) for i in range(8)]
c=[sum(1<<(8*i+j) for i in range(8)) for j in range(8)]
L=r+c

def masks(lines):
    return [union(g) for g in lines]

def union(lines):
    out=0
    for line in lines:
        out|=line
    return out

def cohort(n):
    return sum(1<<(8*i+(i+j)%8) for i,j in
               list((i,j) for j in range(8) for i in range(8))[:n])

pure=masks(chain(combinations(r,5),combinations(c,5)))
mixed=masks(combinations(L,5))
tops=[100]*65; profiles=0
for occ in combinations_with_replacement(range(9),8):
    tops[sum(occ)]=min(tops[sum(occ)],sum(occ[3:]))
    profiles+=1
expected=(8,14,15,16,22)
checks={}
for n in range(65):
    a,j=divmod(n,8); bound=5*a+min(5,j)
    m=cohort(n)
    assert m.bit_count()==n
    assert tops[n]==bound==max((m&u).bit_count() for u in pure)
    assert bound==max((m&u).bit_count() for u in mixed)
    d=max(0,n-bound-1)
    if d:
        for e,z in ((0,1),(1,0),(1,1),(2,0),(2,1)):
            if (e,z)==(0,1):
                passes=d>=2
            else:
                passes=d>2*e+z
            if passes:
                checks.setdefault((e,z),n)
assert tuple(checks.values())==expected
print(f'GEOMETRY-CONTROLS-PASS cohorts=65 occupancy_profiles={profiles} mixed_line_unions_per_cohort={len(mixed)} endpoints={expected}')

# Each participant in the chosen 14 cohort lies outside an actual
# size-11 stale view (five double rows plus one off-target spill).
m=cohort(14); doubles=[line for line in r if (line&m).bit_count()==2]
pivotal=0
for i in range(64):
    if (m>>i)&1:
        u=union([line for line in doubles if not ((line>>i)&1)][:5])
        remainder=m&~u&~(1<<i)
        assert remainder
        stale=(m&u)|(remainder&-remainder)
        assert stale.bit_count()==11 and not ((stale>>i)&1)
        pivotal+=1
assert pivotal==14

P=17
rng=Random(20_261_130)
def evalp(coeff,x):
    return sum(v*pow(x,k,P) for k,v in enumerate(coeff))%P
def wts(xs):
    return [pow(prod((x-z)%P for z in xs if x!=z)%P,-1,P) for x in xs]
def synd(y,w,xs,power):
    return sum(v*a*pow(x,power,P) for x,v,a in zip(xs,y,w))%P
def decode14(y,w,xs):
    s0,s1=(synd(y,w,xs,k) for k in (0,1))
    if s0:
        x=s1*pow(s0,-1,P)%P
        if x not in xs:
            return None
        i=xs.index(x)
        y=list(y)
        y[i]=(y[i]-s0*pow(w[i],-1,P))%P
    if any(synd(y,w,xs,k) for k in (0,1)):
        return None
    return synd(y,w,xs,2)
count=0
for n in (8,14):
    xs=list(range(1,n+1)); ws=wts(xs)
    for _ in range(64):
        coeff=[rng.randrange(P) for _ in range(n-(1 if n==8 else 2))]
        good=[evalp(coeff,x) for x in xs]
        assert not synd(good,ws,xs,0)
        if n==14:
            assert decode14(good,ws,xs)==coeff[-1]
        for i in range(n):
            for v in range(1,P):
                bad=good[:]; bad[i]=(bad[i]+v)%P
                if n==8:
                    assert synd(bad,ws,xs,0)!=0
                else:
                    assert decode14(bad,ws,xs)==coeff[-1]
                count+=1
print(f'ERROR-CONTROLS-PASS single_substitutions={count} pivotal14={pivotal}')

# Prior Hall state: two orientation sums preserve independent parity checks.
from itertools import permutations
PP=257
def evaluate(a,x):
    return sum(v*pow(x,j,PP) for j,v in enumerate(a))%PP
def zero_weights(xs):
    return {x:prod((-y)*pow((x-y)%PP,-1,PP) for y in xs if x!=y)%PP for x in xs}
split=0
for _ in range(128):
    roster=list(zip(range(1,9),rng.sample(range(1,9),8)))
    for sizes in ((1,),(0,2)):
        uv=[[0]*8,[0]*8]; K=0
        for orientation in (0,1):
            for d in sizes:
                t=7-d
                for D in combinations(range(1,9),d):
                    picked=[i for i,z in enumerate(roster) if z[1-orientation] not in D]
                    xs=[roster[i][orientation] for i in picked]
                    assert len(xs)==t+1
                    p=[rng.randrange(PP) for j in range(t)]
                    K=(K+p[0])%PP
                    w=zero_weights(xs)
                    for i,x in zip(picked,xs):
                        uv[orientation][i]=(uv[orientation][i]+w[x]*evaluate(p,x))%PP
            assert sum(z[orientation]*t for z,t in zip(roster,uv[orientation]))%PP==0
            for j,z in enumerate(roster):
                est=-sum(z2[orientation]*uv[orientation][i] for i,z2 in enumerate(roster) if i!=j)
                assert est*pow(z[orientation],-1,PP)%PP==uv[orientation][j]
                assert z[orientation]%PP
        assert sum(chain.from_iterable(uv))%PP==K
        split+=1

invs=[pow(x,-1,PP) for x in range(1,9)]
affine=0
for ys in permutations(invs):
    a=(ys[1]-ys[0])*pow((invs[1]-invs[0])%PP,-1,PP)%PP
    b=(ys[0]-a*invs[0])%PP
    if all((a*x+b-y)%PP==0 for x,y in zip(invs,ys)):
        affine+=1
assert 1<=affine<=56
print(f'HALL-PARITY-CONTROLS-PASS comparisons={split} affine_matchings_toy_labels={affine}/40320')
