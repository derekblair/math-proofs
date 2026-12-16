#!/usr/bin/env python3
"""Independent, standard-library audit of the rational pseudo-profile."""
from fractions import Fraction
from itertools import combinations
from collections import Counter
from math import comb
from pathlib import Path
import json
from check_controls import local_graph
E,Q=local_graph(3)
cats=((False,1),(False,2),(True,0),(True,1))
a=[[] for _ in cats]
for (x,y),(v,w) in combinations(E,2):
    i,j=x^y,v^w
    key=(i!=j,((x^v)&~(i|j)).bit_count())
    if key in cats:a[cats.index(key)].append(((x,y),(v,w)))
profiles=set()
for t in range(1<<12):
    X={e for j,e in enumerate(E) if t>>j&1}
    if any(q<=X for q in Q):continue
    freq=Counter(v for e in X for v in e)
    z=sum(not(X&q) for q in Q)
    o=sum(len(X&q)==2 and len({x^y for x,y in X&q})==1 for q in Q)
    profiles.add((len(X),*(sum(e in X and f in X for e,f in b) for b in a),
                     z,o,sum(t==3 for t in freq.values())))
profiles=sorted(profiles)
assert len(profiles)==92
v=json.loads(Path(__file__).with_name("INTEGER-MOMENT.json").read_text())
assert len(v)==15+92+2 and all(type(x) is int and x>=0 for x in v)
p=Fraction(683,1024);N=1792
PP=[Fraction(v[j],1024 if j==0 else 512*comb(7,j)) for j in range(8)]
OO=[Fraction(v[8+j],7168*comb(6,j)) for j in range(7)]
freq=v[15:-2]
assert sum(freq)==N and PP[0]==p
assert all(2*p-1<=x<=p for x in PP+OO)
means=[sum(c[j]*m for c,m in zip(profiles,freq)) for j in range(8)]
assert means[0]==21*683
assert means[1:5]==[N*d*z for d,z in zip(map(len,a),[PP[1],PP[2],OO[0],OO[1]])]
assert means[5:7]==[6*v[-2],6*v[-1]] and v[-2:] == [6,5]
assert means[-1]==3420 and OO[0]==Fraction(2990,7168)
def coeff(L,k,z):
    return sum((-1)**j * comb(z,j)*comb(L-z,k-j)
               for j in range(k+1) if 0<=j<=z and 0<=k-j<=L-z)
for w in range(8):
    h=sum(a*coeff(7,t,w) for t,a in enumerate(PP))
    if w==7:
        assert h>=0
        continue
    k=2*sum(a*coeff(6,t,w) for t,a in enumerate(OO))
    assert h-k>=0 and h+(7-w)*k>=0
    if w==0:assert h+7*k==683*p
print('integer 683 pseudo-profile verified exactly; no 683-edge graph is asserted')
