"""Literal Hamilton counts after repeatedly replacing one non-exposed vertex."""
from functools import cache
from itertools import pairwise
from pathlib import Path
from runpy import run_path
P=run_path(str(Path(__file__).with_name("check-all-odd-17.py")))
cyc,matching=P["cyc"],P["matching"]

def table(R,C):
    V=set(R);n=len(V)
    red=cyc(R)
    assert len(red)==n and not red & set().union(*(cyc(c) for c in C))
    who={v:i for i,c in enumerate(C) for v in c}
    cells={}
    for u,v in pairwise(R+R[:1]):
        a,b=who[u],who[v]
        if a==b:continue
        W=C[3-a-b]
        M=red | matching(C[a],u) | matching(C[b],v)
        for z in W:
            E=M | matching(W,z)
            A={x:set() for x in V}
            for x,y in E:
                A[x].add(y);A[y].add(x)
            @cache
            def go(x,U):
                if not U:return int(u in A[x])
                return sum(go(y,U-{y}) for y in A[x]&U)
            cells[u,v,z]=go(v,frozenset(V-{u,v}))
    return cells

def insert(L,w,S):
    i=L.index(w)
    return L[:i]+S+L[i+1:]

from itertools import product
Q=run_path(str(Path(__file__).with_name("check-all-odd-19.py")))
seeds=[(tuple(range(17)),P["GREEN_TRIANGLES"]+(c,)) for c in P["THIRDS"]]
seeds.append((Q["R"],(Q["A"],Q["B"],Q["C"])))
for (R,C),pattern in product(seeds,[(1,3,0,4,2),(1,3,0,4,6,2,5)]):
    w=14
    F=table(R,C)
    assert all(x%2 for x in F.values()) and len(F)==36
    limit=3 if len(pattern)==5 else 1
    for j in range(limit+1):
        n=len(R)
        print(n,'vertices;',len(F),'unchanged exact counts;',flush=True)
        if j==limit:break
        T=(n,n+1,w,*range(n+2,n+len(pattern)-1))
        assert all(R[(R.index(w)+k)%n] in C[2] for k in [-1,1])
        R=insert(R,w,T)
        C=C[:2]+(insert(C[2],w,tuple(T[i] for i in pattern)),)
        assert table(R,C)==F
