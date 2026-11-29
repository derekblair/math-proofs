"""Independent exact Laurent collision replay with a union-bound profile."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path
from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form
import json,sys
k=int(sys.argv[1])
rows=json.loads(Path(sys.argv[2]).read_text())
def pack(c):
    return tuple(sorted((p,v) for p,v in c.items() if v))
def minus(a,b):
    c=Counter(dict(a));c.subtract(dict(b));return pack(c)
@lru_cache(maxsize=4096)
def profile(e,w):
    hs=[(0,e,0,())]; A=[]
    for i,t in enumerate(w):
        s=(-1)**i;old=e
        e+=s*(0,1,k)[t]
        if t==2:A.append((min(old,e) if k>0 else max(old,e),s))
        z=0;c=Counter()
        for lev,d in reversed(A):
            c[lev,z-(d<0)]+=d;z+=d
        hs.append((1-i%2,e,z,pack(c)))
    assert hs[0][:3]==hs[-1][:3]
    eq=set();mixed={};span=0
    for u,v in combinations(hs[:-1],2):
        if u[0]!=v[0]:continue
        span=max(span,abs(u[1]-v[1]))
        if u[1]!=v[1]:continue
        if u[2]==v[2]:
            z=minus(u[3],v[3]);assert z
            if z[0][1]<0:z=tuple((a,-c) for a,c in z)
            eq.add(z)
        else:
            a,b=sorted((u,v),key=lambda f:f[2])
            n=b[2]-a[2];assert n>0
            mixed.setdefault(n,set()).add(tuple(((e,j-a[2]),c) for (e,j),c in minus(a[3],b[3])))
    return hs[-1][3],tuple(sorted(eq)),tuple((r,len(mixed[r])) for r in sorted(mixed)),span
@lru_cache(maxsize=30000)
def hnf(rows):
    K=sorted({z for q in rows for z,c in q})
    if not K:return ()
    H=hermite_normal_form(Matrix([[dict(q).get(i,0) for q in rows] for i in K]))
    return tuple(tuple((x,int(H[j,k])) for j,x in enumerate(K) if H[j,k]) for k in range(H.cols))
def member(H,v):
    return not v or hnf(H+(v,))==H
seen={};prof=set();stats=Counter();bounds=0
def verify(i,H):
    global bounds
    assert 0<=i<len(rows)
    if i in seen:
        assert seen[i]==H
        return
    seen[i]=H
    o,w,links=rows[i]
    assert len(w) in (4,8,16,32) and all(a!=b for a,b in zip(w,w[1:]+w[:1]))
    f,eq,mixed,span=profile(o,tuple(w))
    assert member(H,f) and len(eq)==len(links)
    prof.add(mixed)
    stats[len(w)]+=1
    bounds=max(bounds,span)
    for z,j in zip(eq,links):
        assert not member(H,z)
        new=hnf(H+tuple(tuple(((e,t+d),c) for (e,t),c in z) for d in range(-2,3)))
        verify(j,new)

verify(0,())
assert len(rows)==len(seen)
print(k,len(rows),stats,"span",bounds)
print("componentwise maximal dedup profiles", [p for p in sorted(prof) if not any(p!=q and all(v<=dict(q).get(j,0) for j,v in p) for q in prof)])

if k == 2:
    assert len(rows) == 1324 and dict(stats) == {16:1062, 32:262} and bounds == 7
    assert all(dict(p).get(1, 0) <= 9 and dict(p).get(2, 0) <= 1
               and (2 not in dict(p) or dict(p).get(1, 0) <= 6)
               and all(r in (1,2) for r,_ in p) for p in prof)
