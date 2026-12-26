#!/usr/bin/env python3
"""Independently check cubic linearization and complete positive assignments."""
import random
R=random.Random(20261204)
faces=[[x for x in range(64) if x&t==x] for t in range(64)]
tri=[t for t in range(64) if t.bit_count()==3]
def mob(a,t):
    return sum((-1)**((x^t).bit_count())*a[x] for x in faces[t])
def parity(v):return v.bit_count()%2
for _ in range(512):
    Q=R.sample([t for t in range(64) if t.bit_count()<=2],R.randrange(23))
    eta=[sum(t&x==t for t in Q)%2 for x in range(64)]
    A=R.sample(range(64),R.randrange(24)); chosen=R.sample(A,R.randrange(len(A)+1))
    mask=0
    for x in chosen:mask^=x
    const=R.randrange(2)
    d=[u^parity(mask&x)^const for x,u in enumerate(eta)]
    for t in tri:
        k=sum((mob([e*((x>>j)&1) for x,e in enumerate(eta)],t)&1)<<j for j in range(6))
        assert (mob(d,t)-mob(eta,t))%4==2*parity(mask&k)
        assert parity(mask&k)==sum(parity(x&k) for x in chosen)%2
for _ in range(256):
    a,b,z=R.sample(range(64),3)
    c=[0]*64;c[a]=2;c[b]=2;c[z]=4
    D=[sum((1-2*parity(x&y))*v for x,v in enumerate(c))//4 for y in range(64)]
    odd=[v%2 for v in c]
    A=R.sample(range(64),R.randrange(1,18)); chosen=R.sample(A,R.randrange(len(A)+1))
    mask=0
    for x in chosen:mask^=x
    eta=[(D[x]&1)^parity(x&mask) for x in range(64)]
    e=[(v>>1)&1 for v in D]
    for t in range(64):
        deg=t.bit_count()
        if deg<3:continue
        target=(-1)**deg*(1<<(deg-2))*sum(odd[x] for x in range(64) if x&t==t)
        r=mob(eta,t)-target
        assert not r%2
        k=sum((mob([u*((x>>j)&1) for x,u in enumerate(eta)],t)&1)<<j for j in range(6)) if deg==3 else 0
        assert (mob(e,t)+sum(parity(x&k) for x in chosen))%2==(r//2)%2
print("512 exact cubic affine-change identities and 256 exact complete positive assignments")
