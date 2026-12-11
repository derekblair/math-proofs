"""Exact weighted projection count for the normalized singleton fibre constraints."""
from collections import Counter
from itertools import product, combinations
from functools import lru_cache
from math import comb
from pathlib import Path
import sys

@lru_cache(None)
def profile(r, d, total):
    cap=1<<(r-d)
    n=1<<d
    chars=[[1-2*((x>>i)&1) for i in range(d)] for x in range(n)]
    counts=Counter()
    def go(x,left,key,w):
        if x==n:
            if left==0:
                counts[key]+=w
            return
        for c in range(max(0,left-cap*(n-x-1)),min(left,cap)+1):
            go(x+1,left-c,tuple(a+c*b for a,b in zip(key,chars[x])),
               w*comb(cap,c))
    go(0,total,(0,)*d,1)
    assert sum(counts.values())==comb(1<<r,total)
    return counts

def exact(r,j,support):
    n=1<<r
    assert len(support)==8
    ds=[y for y in range(1,n)
        if sum((y&x).bit_count()%2 for x in support) in (1,7)]
    span={0}
    for y in ds:
        assert y not in span
        span|={x^y for x in span}
    q=1<<(7-r)
    a=16//q
    profiles=[profile(r,len(ds),a+1)]+[profile(r,len(ds),a)]*(q-1)
    # Transpose allowed local amplitude rows into projected fibre vectors.
    zero=(0,)*(q-1)
    menu=[(1,)+zero,(-3,)+zero]
    for i in range(1,q):
        for sign in (-2,2):
            v=[-1]+list(zero)
            v[i]=sign
            menu.append(tuple(v))
    kept=0
    alive=0
    for rows in product(menu,repeat=len(ds)):
        cols=tuple(zip(*rows)) if ds else ((),)*q
        w=1
        for col,p in zip(cols,profiles):
            w*=p[col]
        kept+=w
        alive+=bool(w)
    universe=comb(n,a+1)*pow(comb(n,a),q-1)
    assert 0<kept<=universe
    cap=1<<(r-len(ds))
    assert kept%cap==0 and universe%n==0
    return r,j,len(ds),alive,kept//cap,universe//n

# Direct independent amplitude histograms on small cubes.
checks=0
for r in range(1,5):
    for d in range(r+1):
        for k in range(min(5,1<<r)+1):
            brute=Counter(tuple(sum(1-2*((x>>i)&1) for x in X)
                                for i in range(d))
                          for X in combinations(range(1<<r),k))
            assert profile(r,d,k)==brute
            checks+=1
print("brute amplitude controls",checks)
for line in Path(sys.argv[1]).read_text().splitlines():
    r,j,*support=map(int,line.split())
    print(*exact(r,j,support),flush=True)
