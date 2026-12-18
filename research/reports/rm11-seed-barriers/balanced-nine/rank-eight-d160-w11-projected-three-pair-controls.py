#!/usr/bin/env python3
from collections import Counter
from random import Random
rng=Random(185207)
for i in range(1800):
    p=i%2
    D=rng.sample(range(128),11-p)
    F=[x+128*rng.randrange(2) for x in D]
    if p:
        x=rng.choice(F)
        F.append(x^128)
    K=set(rng.sample(D,rng.randrange(5,len(D)+1)))
    counts=Counter(x^y for x in F for y in F if x<y)
    for d in range(1,128):
        h=sum(x<(x^d) and (x^d) in D for x in D)
        known=sum(x<(x^d) and (x^d) in K for x in K)
        assert max(counts[d],counts[d^128])<=h<=known+len(D)-len(K)
print('original-lift/projected-ceiling controls',1800*127)

for i in range(900):
    p=i%2
    D=set(rng.sample(range(128),11-p))
    periods={d for d in range(1,128) if {x^d for x in D}==D}
    if p:assert len(periods)<=1
    else:assert not periods
    F=[x+128*rng.randrange(2) for x in D]
    if p:F.append(rng.choice(F)^128)
    C=Counter(x^y for x in F for y in F if x<y)
    for d in range(1,128):
        if C[d]+C[d^128]>=6:assert p and d in periods
assert [(b,min(5+b,24-b),min(24-b,5+b)) for b in (4,15)]==[(4,9,9),(15,9,9)]
print('balanced-cut period and combined lift controls',900*127)

for i in range(400):
    d=rng.randrange(1,128)
    D={x^t for x in rng.sample([u for u in range(128) if u<(u^d)],5) for t in (0,d)}
    periods={e for e in range(1,128) if {x^e for x in D}==D}
    assert periods=={d}
    F=[x+128*rng.randrange(2) for x in D]
    F.append(rng.choice(F)^128)
    C=Counter(x^y for x in F for y in F if x<y)
    assert {e for e in range(1,128) if C[e]+C[e^128]>=6}=={d}
print('non-vacuous unique-period controls',400)
