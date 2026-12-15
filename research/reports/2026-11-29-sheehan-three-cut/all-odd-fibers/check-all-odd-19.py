"""Independently check the order-19 witness with immutable remaining vertex sets."""
from functools import cache
from itertools import pairwise
from pathlib import Path
from runpy import run_path
P=run_path(str(Path(__file__).with_name("check-all-odd-17.py")))
R=tuple(range(14))+(17,18,14,15,16)
A,B=P["GREEN_TRIANGLES"]
C=(3,14,8,15,10,6,17,12,18,16,5,1,13)
E=P["cyc"]
M=P["matching"]
V=frozenset(R)
red=E(R)
green=E(A)|E(B)|E(C)
assert len(V)==19 and sorted(A+B+C)==list(range(19)) and not red&green

def count(edges,u,v):
    adjacency={x:{y for y in V if frozenset((x,y)) in edges} for x in V}
    @cache
    def go(x,W):
        if not W:return int(u in adjacency[x])
        return sum(go(y,W-{y}) for y in W&adjacency[x])
    return go(v,V-{u,v})

def exact():
    classes=[A,B,C]
    col={x:i for i,L in enumerate(classes) for x in L}
    for u,v in pairwise(R+R[:1]):
        a,b=col[u],col[v]
        if a==b:continue
        L=classes[3-a-b]
        T=red|M(classes[a],u)|M(classes[b],v)
        row=[count(T|M(L,z),u,v) for z in L]
        assert all(n%2 for n in row)
        yield (u,v),row

if __name__=='__main__':
    rows=list(exact())
    assert len(rows)==12 and sum(len(x) for _,x in rows)==36
    for e,x in rows:print(e,x)
    # Produce a separate alternate by literal search, keeping red 0--1.
    def find(L,W):
        if not W:return L if E(L)!=red and frozenset((L[-1],L[0])) in red|green else None
        for y in sorted(W):
            if frozenset((L[-1],y)) not in red|green:continue
            out=find(L+(y,),W-{y})
            if out is not None:return out
    Q=find((0,1),V-{0,1})
    assert Q and E(Q)<=red|green and E(Q)!=red
    print("alternate",Q)
