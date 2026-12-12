#!/usr/bin/env python3
from random import Random
from itertools import product

def L(w):p,v=w;return v,p
def R(w):p,v=w;return v,p^v
def add(x,y):return x[0]^y[0],x[1]^y[1]
def fork(P,Q):
    return {add(L(p),R(q)) for p,q in product(P,Q)}
def line(P,free,values):
    return any(all((u,x) in P if free==0 else (x,u) in P for u in values)
               for x in {a[1-free] for a in P})
rng=Random(619791)
even=[i for i in range(64) if i.bit_count()%2==0]
odd=[i for i in range(64) if i.bit_count()%2==1]
checked=0;paths=0
for n in (0,1,2,7,31):
    for i in range(64):
        u=rng.choice(even);v=rng.choice(odd)
        p={(a,v) for a in even}|{(u,b) for b in odd}
        for step in range(n):
            q={(rng.choice(even),rng.choice(odd)) for _ in range(1+step%5)}
            p=fork(p,q)
            assert line(p,0,even) and line(p,1,odd)
            assert all(a in even and b in odd for a,b in p)
            checked+=1
        high={(a,rng.choice(odd)) for a in even}
        low={(rng.choice(even),b) for b in odd}
        assert p&high and p&low
        paths+=1
# Sharp methodological caveat: an H-only source rotates at one fixed arm
# into V-only, and can then miss a full low projection.
p={(u,1) for u in even}
q={(0,1)}
p=fork(p,q)
assert not line(p,0,even) and line(p,1,odd)
a=next(k for k in even if k!=next(iter(p))[0])
other={(a,v) for v in odd}
assert not (p&other)
print("exact artificial six-coordinate path controls",paths, "with",checked,"forks")
print("single H-only path vs full low projection: exact negative control")
