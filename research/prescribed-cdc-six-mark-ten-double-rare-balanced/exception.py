"""Explore the single unpruned all-short double-rare maximal shape."""
from itertools import permutations
from functools import cache
from collections import Counter
from atlas_transport import decode, adj, auto, I, bij_to
from rank_symmetry import tag_maps
import sys

def rooted(G, assignments, L):
    assert sum(L)==1
    e=L.index(1)
    X={u:[] for u in range(19)}
    for i,(a,b) in enumerate(G):
        if i==e:
            X[a].append(18);X[b].append(18);X[18].extend([a,b])
        else:
            X[a].append(b);X[b].append(a)
    T=dict(assignments)
    def tree(u,p):
        if u in T:return tuple(T[u])
        l,r=(v for v in X[u] if v!=p)
        return tuple(sorted((tree(l,u),tree(r,u)),key=str))
    return tree(18,-1)

@cache
def profile(T,c):
    if isinstance(T[0],int):
        u,v=T
        return frozenset((a<<(2*u))^((a^c)<<(2*v)) for a in (1,2,3) if a!=c)
    l,r=T
    return frozenset(x^y for a in (1,2,3) if a!=c for x in profile(l,a) for y in profile(r,c^a))

if __name__=='__main__':
    exceptional=[decode(line) for line in open(sys.argv[1]) if tuple(line.split()[-17:]).count('2')==0]
    assert len(exceptional)==1
    G,T,L=exceptional[0]
    A=tag_maps(I[1])
    for shape,E in zip((3,7),I):
        M=auto(E);Q=bij_to(E)
        words={}
        for a in A:
            f=[(u,Q[a[i]]) for u,i in T]
            cand={rooted(G,[(u,E[p[i]]) for u,i in f],L) for p in M}
            w=min(cand,key=str); words.setdefault(w,profile(w,1))
        print(shape,len(words),sorted(Counter(map(len,words.values())).items()))
        for w,V in words.items():
            if len(V)<1024:
                print('missing first',w,len(V),sorted(set(range(4096))-V)[:3]);break
