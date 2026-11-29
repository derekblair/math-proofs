"""Independent exact Laurent collision replay with a union-bound profile."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path
from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form
from sympy.polys.domains import GF
from sympy.polys.matrices import DomainMatrix
import json,sys
k=int(sys.argv[1])
cap=int(sys.argv[3])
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
            c[lev,(z-(d<0))%2]+=d;z+=d
        hs.append((1-i%2,e,z%2,pack(c)))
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
    while H.cols:
        les=DomainMatrix.from_Matrix(H).convert_to(GF(2)).nullspace().to_list()
        if not les:break
        V=[]
        for r in les:
            z=H*Matrix([int(x) for x in r])
            assert all(x%2==0 for x in z)
            V.append(Matrix([int(x)//2 for x in z]))
        H1=hermite_normal_form(Matrix.hstack(H,*V))
        assert H1!=H
        H=H1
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
    if len(rows[i])==2:
        label,e=rows[i]
        assert label=="base" and k==2
        assert member(H,(((e,0),1),((e,1),1)))
        stats["base"]+=1
        return
    o,w,links=rows[i]
    assert len(w) in (4,8,16,32) and all(a!=b for a,b in zip(w,w[1:]+w[:1]))
    f,eq,mixed,span=profile(o,tuple(w))
    assert member(H,f) and len(eq)==len(links)
    assert sum(v for r,v in mixed)<=cap
    prof.add(mixed)
    stats[len(w)]+=1
    bounds=max(bounds,span)
    for z,j in zip(eq,links):
        assert not member(H,z)
        new=hnf(H+tuple(tuple(((e,(t+d)%2),c) for (e,t),c in z) for d in range(2)))
        verify(j,new)

verify(0,())
assert len(rows)==len(seen)
print(k,len(rows),stats,"span",bounds)
print("componentwise maximal dedup profiles", [p for p in sorted(prof) if not any(p!=q and all(v<=dict(q).get(j,0) for j,v in p) for q in prof)])
