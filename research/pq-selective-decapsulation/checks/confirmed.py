"""Exact synthetic tests; this does not call or implement a real KEM."""
from collections import Counter
from itertools import combinations,product
from math import comb,ceil

def unanimous(rows, tau):
    matches={key for tag,key in rows if tag==tau}
    return next(iter(matches)) if len(matches)==1 else None

q,n,t,f=5,4,3,1
polys=list(product(range(q),repeat=t))
pts=range(n)
profiles=list(combinations(pts,t))
def ev(p,x):
    return sum(a*x**j for j,a in enumerate(p))%q
lookup={S:{tuple(ev(p,x) for x in S):p[f:] for p in polys}
        for S in profiles}
assert all(len(m)==q**t for m in lookup.values())
cases=0
for p in polys:
    genuine=p[f:]
    x=tuple(ev(p,j) for j in pts)
    for i,z in product(pts,range(q)):
        vector=x[:i]+(z,)+x[i+1:]
        R=[lookup[S][tuple(vector[x] for x in S)] for S in profiles]
        assert genuine in R
        for c in range(9):
            # Includes no collisions, pervasive collisions, and matching
            # collisions whose returned key equal to the genuine one.
            def table(k):
                a,b=k
                return ((a*q+b)%(1 if c==0 else c+1),
                        (a+b)%3 if c<6 else (a*q+b))
            tau,key=table(genuine)
            rows=[table(p) for p in R]
            ans=unanimous(rows,tau)
            assert ans is None or ans==key
            if c>=6 and all(table(k)[0]!=tau for k in R if k!=genuine):
                assert ans==key
            cases+=1

# Exact no-check unique-decoding boundary, not an implementation test.
F0=(0,0,0)
F1=(0,-1,1)
a=tuple(ev(F0,j) for j in pts)
b=tuple(ev(F1,j) for j in pts)
mid=a[:3]+b[3:]
assert sum(u!=v for u,v in zip(a,b))==2
assert F0[f:] != F1[f:]
assert sum(u!=v for u,v in zip(a,mid))==sum(u!=v for u,v in zip(b,mid))==1

# Symbolic fake independence: the only entry sharing secret Y carries
# the genuine tau; its body is allowed only under a different public tag.
view_checks=0
for tau,others_bits in product(range(2),range(32)):
    cache={
        ('body',1):(others_bits%2,(others_bits>>1)%2),
        ('other',0):((others_bits>>2)%2,(others_bits>>3)%2),
        ('other',1):((others_bits>>4)%2,1)
    }
    for body,want,flags in product(['body','other'],range(2),range(4)):
        if body=='body' and want==tau:
            continue
        def transcript(secret):
            d={**cache,('body',0):(tau,secret)}
            rows=[d[body,j] for j in range(2) if flags&(1<<j)]
            return unanimous(rows,want),tuple(tag==want for tag,_ in rows)
        assert transcript(0)==transcript(1)
        view_checks+=1

# Covering bound, exact e=1 construction, and the minimal m=t+e
# case where every complement must appear.
cover_checks=0
for m in range(1,11):
    for v in range(1,m+1):
        d=m-v
        if not d:continue
        blocks=[set(range(i,min(i+d,m))) for i in range(0,m,d)]
        blocks=[b|set(sorted(set(range(m))-b)[:d-len(b)]) for b in blocks]
        assert len(blocks)==ceil(m/d) and set().union(*blocks)==set(range(m))
        for e in range(d+1):
            universe=set(combinations(range(m),e))
            den=comb(d,e)
            all_e=set().union(*(set(combinations(B,e))
                                  for B in combinations(range(m),d)))
            assert all_e==universe
            if d==e:
                assert len(universe)==comb(m,d) and den==1
            cover_checks+=1

# Exact output split and mark-table marginal construction (tag length 2,
# output key 1): independently mark each fixed point with chance 1/4.
fixed_tag=1
outputs=[(a,b) for a,b in product(range(4),range(2)) if a!=fixed_tag]
row=Counter()
for blank,mark,key in product(outputs,range(4),range(2)):
    # Unmarked output draws uniform from the 3 other tags; marked output
    # draws uniform key and tag fixed_tag.
    row[(fixed_tag,key) if mark==0 else blank]+=1
assert len(row)==8 and len(set(row.values()))==1
assert 4*1088+32+16==4400 and 5*1088+64==5504
print('PASS',cases,'one-wrong-word exact candidate/unanimity cases;',
      view_checks,'same-body fake secrecy checks;',cover_checks,
      'covering parameter controls; uniform tag-slice mark construction')

# Tight deterministic public tag and exact equivalence to ordinary degree 1
# when keeping enough field entropy for a single field-word pre-key.
lines=list(product(range(q),repeat=2))
old={tuple(ev(v,i) for i in range(3)):v for v in polys}
small={S:{tuple(ev(v,i) for i in S):v for v in lines}
       for S in combinations(range(n),2)}
tag_fibers={}
for P in polys:
    for j in range(n):
        tag_fibers.setdefault((j,ev(P,j),P[-1]),set()).add(P[1:])
assert set(map(len,tag_fibers.values()))=={5}
# A set of polynomials sharing exactly two fixed coordinates contains
# five distinct high parts, all pairwise confusable under one error.
fiber=[P for P in polys if (ev(P,0),ev(P,1))==(0,0)]
assert len({P[1:] for P in fiber})==5
assert all(sum(ev(P,j)!=ev(Q,j) for j in range(n))<=2
           for P,Q in combinations(fiber,2))
public=Counter()
det_checks=0
for X in product(range(q),repeat=n):
    P=old[X[:3]]
    high=(0,0,P[-1])
    low=P[:2]
    offset=(X[3]-ev(P,3))%q
    D=small[(0,1)][tuple(ev(high,j) for j in (0,1))]
    translated=tuple((u+v)%q for u,v in zip(low,D))
    assert translated==small[(0,1)][X[:2]]
    lower_B=((ev(high,2)-ev(D,2))%q,
             (offset+ev(high,3)-ev(D,3))%q)
    assert all((X[j]-ev(translated,j))%q==lower_B[j-2] for j in (2,3))
    public[(P[-1],offset,lower_B)]+=1
    eval_low=tuple(ev(low,i) for i in range(n))
    for i,w in product(range(n),range(q)):
        y=eval_low[:i]+(w,)+eval_low[i+1:]
        L={small[S][tuple(y[i] for i in S)] for S in small}
        choices=[v for v in L if sum(ev(v,j)==y[j] for j in range(n))>=3]
        assert choices==[low]
        det_checks+=1
assert len(public)==25 and len({b for _,_,b in public})==25
assert set(public.values())=={25}
print('PASS',det_checks,'zero-error reconstructions,',
      len(tag_fibers),'conditional tag entropy fibers,',
      len(public),'bijective public reparametrization cases')
