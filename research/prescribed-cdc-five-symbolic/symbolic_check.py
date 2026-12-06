"""Independent exact palette model controls for the symbolic fork."""
from functools import cache
from random import Random

@cache
def F(t, c):
    if isinstance(t, int):
        return frozenset((c << (2*t),))
    x,y=(i for i in (1,2,3) if i!=c)
    return frozenset(a^b for l,r in ((x,y),(y,x)) for a in F(t[0],l) for b in F(t[1],r))
def pack(f):
    a=sum(((f>>(2*i))&1) << i for i in range(4))
    b=sum(((f>>(2*i+1))&1) << i for i in range(4))
    return b,a
def expr(t):
    if isinstance(t,int):
        return {(0, (1<<t) & 15)}
    X,Y=map(expr,t)
    H={(v^q^w,p^w) for p,v in X for q,w in Y}
    return H|{(p,v^p) for p,v in H}
def shape(n, rng):
    if n==1:return rng.randrange(5)
    k=rng.randrange(1,n)
    return shape(k,rng),shape(n-k,rng)
R=Random(5505)
for n in range(1,17):
    for sample in range(50):
        T=shape(n,R)
        assert expr(T)==set(map(pack,F(T,1)))
print("800 independent marked-binary-tree controls through 16 leaves")
