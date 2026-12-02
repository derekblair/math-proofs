"""Literal two disjoint paths, independent from active green subset enumeration."""
from itertools import permutations
from functools import cache
from collections import Counter

def audit(m,p):
    V=set(range(2*m));T=(0,m-1,m,2*m-1)
    G={i:set() for i in V}
    for a,b in [(i,i+1) for i in range(2*m-1) if i!=m-1]+[(i,m+p[i]) for i in range(m)]:
        G[a].add(b);G[b].add(a)
    @cache
    def paths(U,x,y):
        if not U:return int(x==y)
        if x==y:return 0
        return sum(paths(U-{z},z,y) for z in G[x]&U)
    mid=sorted(V-set(T));rows=[]
    for b in T[1:]:
        a=T[0];c,d=sorted(set(T)-{a,b});h=0
        for mask in range(1<<len(mid)):
            W={v for i,v in enumerate(mid) if mask>>i&1}
            h+=paths(frozenset(W|{b}),a,b)*paths(frozenset(set(mid)-W|{d}),c,d)
        rows.append(h)
    return rows
total=0
for m in range(2,6):
    for p in permutations(range(m)):
        v=audit(m,p);assert sum(v)>=2,(m,p,v)
        total+=1
print(total,'literal spanning two-path cover tables independently checked')
