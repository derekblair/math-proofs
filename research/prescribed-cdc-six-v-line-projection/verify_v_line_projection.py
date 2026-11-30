#!/usr/bin/env python3
"""Independent literal equality check; synthetic ternary-color load profiles."""
import random
from functools import reduce
from operator import xor
from itertools import product

N=6
TAU=(0,1,3,2)
LEFT=(0,2,1,3)
RIGHT=(0,3,1,2)
X=lambda *ws: tuple(map(lambda q:reduce(xor,q),zip(*ws)))
def recol(w,pal): return tuple(map(pal.__getitem__,w))
def projection(w,x): return tuple(z&1 for z in w[:-1]),w[x]>>1
def random_profile(rng,x,n):
    out=set()
    active=[i for i in range(N) if i!=x]
    for _ in range(n):
        w=[0]*N
        for i in active[:-1]: w[i]=rng.randrange(4)
        w[active[-1]]=1^reduce(xor,w)
        w=tuple(w)
        out.add(w);out.add(recol(w,TAU))
    return out
def fork(a,b):
    k={X(recol(w,LEFT),recol(v,RIGHT)) for w,v in product(a,b)}
    return k|{recol(w,TAU) for w in k}
def old_a_line(x,a):
    active=[i for i in range(N) if i!=x]
    out=set()
    for bits in product(range(2),repeat=N-2):
        v=[0]*N
        for i,t in zip(active,bits): v[i]=t
        v[active[-1]]=1^reduce(xor,v)
        out.add(tuple(2*s+t for s,t in zip(a,v)))
    return out

def main():
    r=random.Random(79824)
    hits=misses=0
    for trial in range(1600):
        x=r.randrange(N)
        y=r.choice([i for i in range(N) if i!=x])
        anchor=[r.randrange(2) if i!=x else 0 for i in range(N)]
        anchor[y]^=reduce(xor,anchor)
        twig=random_profile(r,y,r.randrange(1,9))
        u,v=r.sample(range(N),2)
        ol=random_profile(r,u,r.randrange(1,9))
        ore=random_profile(r,v,r.randrange(1,9))
        opposing=fork(ol,ore)
        sig=set()
        for final in (tuple(range(4)),TAU):
            A={projection(recol(recol(w,LEFT),final),x) for w in ol}
            B={projection(recol(recol(w,RIGHT),final),x) for w in ore}
            sig|={(X(aa,bb),i^j) for (aa,i),(bb,j) in product(A,B)}
        assert sig=={projection(w,x) for w in opposing}
        line=old_a_line(x,anchor)
        actual=bool(fork(line,twig)&opposing)
        wanted=set()
        for t in twig:
            # Check each literal twig point before tau closes the whole profile.
            exact={(tuple(a^(w>>1)^(w&1) for a,w in zip(anchor[:-1],t[:-1])),t[x]&1)}
            observed={projection(X(recol(w,LEFT),recol(t,RIGHT)),x) for w in line}
            assert exact==observed,(anchor,t,x)
            wanted|=exact
        expected=bool(wanted&sig)
        assert actual==expected,(x,y,anchor,twig,opposing)
        hits+=actual;misses+=not actual
    assert hits and misses
    print('literal iff:',hits,'hits',misses,'misses')

if __name__=='__main__': main()
