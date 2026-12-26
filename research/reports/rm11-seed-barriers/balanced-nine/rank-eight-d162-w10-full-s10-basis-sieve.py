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

seen=set()
for l in sys.stdin:
    a,b,p,q,k=map(int,l.split())
    if not minimal(7,tuple(sorted((a,b)))):continue
    z=[]
    for x,y,s,t in ((a,b,p,q),(b,a,q,p)):
        z.append(((s,t),tuple(sorted(((x>>i)&1)+2*((y>>i)&1) for i in range(7)))))
    token=(k,min(z))
    if token in seen:continue
    seen.add(token);print(l,end='')
