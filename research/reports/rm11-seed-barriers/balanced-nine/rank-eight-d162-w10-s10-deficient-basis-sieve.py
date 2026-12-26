from functools import lru_cache
from itertools import permutations
import sys
@lru_cache(None)
def key(r,E):
    K=[]
    for p in permutations(range(len(E))):
        K.append(tuple(sorted(sum(((E[j]>>i)&1)<<b for b,j in enumerate(p)) for i in range(r))))
    return min(K)
@lru_cache(None)
def minimal(r,E):
    units={1<<i for i in range(r)}
    points=(0,*sorted(units),*E)
    old=key(r,E)
    for x in E:
        for u in units:
            if x&u:
                e=tuple(sorted(y^(x^u) if y&u else y for y in points))
                if key(r,tuple(t for t in e if t and t not in units))<old:return False
        if x.bit_count()%2==0:
            e=tuple(sorted(y^x if y.bit_count()%2==0 else y for y in points))
            if key(r,tuple(t for t in e if t and t not in units))<old:return False
    for u in units:
        e=tuple(sorted(y^u if (y&~u).bit_count()%2==0 else y for y in points))
        if key(r,tuple(t for t in e if t and t not in units))<old:return False
    return True
for l in sys.stdin:
    g=list(map(int,l.split()));r=g[0]
    e=9-r
    E=tuple(sorted(g[3:3+e]))
    if minimal(r,E):print(l,end='')
