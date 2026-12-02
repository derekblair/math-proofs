#!/usr/bin/env python3
"""Exact controls for rotated chain path lengths and graph counts."""
from itertools import permutations, product


def edge(G, x, y):
    assert x != y
    G.setdefault(x, set()).add(y)
    G.setdefault(y, set()).add(x)


def lengths(G, s, t):
    def f(path, seen):
        if path[-1] == t:
            yield path
            return
        for v in G[path[-1]] - seen:
            yield from f(path+[v], seen|{v})
    return {len(path)-1 for path in f([s], {s})}


def all_paths(G, s, t):
    def f(path,seen):
        if path[-1] == t:
            yield tuple(path)
            return
        for v in G[path[-1]] - seen:
            yield from f(path+[v],seen|{v})
    return list(f([s],{s}))


def cycle_lengths(G):
    out=set()
    index={v:i for i,v in enumerate(G)}
    for s in G:
        def dfs(path,seen):
            if len(path)>=3 and s in G[path[-1]]:
                out.add(len(path))
            for w in G[path[-1]]-seen:
                if index[w]>index[s]:
                    dfs(path+[w],seen|{w})
        dfs([s],{s})
    return out


def chain(tiles, links):
    # Each tile is a cycle with orders n and terminal coordinates 0 and distance q.
    names={}
    for i,(n,q) in enumerate(tiles):
        for j in range(n):
            names[i,j]=(i,j)
    for i,w in enumerate(links):
        if w==0:
            names[i+1,0]=names[i,tiles[i][1]]
    G={}
    for i,(n,q) in enumerate(tiles):
        for j in range(n):
            edge(G,names[i,j],names[i,(j+1)%n])
    for i,w in enumerate(links):
        if w==1:
            edge(G,names[i,tiles[i][1]],names[i+1,0])
    return G,names[0,0],names[len(tiles)-1,tiles[-1][1]]


def copy_join(X,Y):
    G={}
    for i,(H,_,_) in enumerate((X,Y)):
        for u,ns in H.items():
            for v in ns:
                edge(G,(i,u),(i,v))
    for j in (1,2):
        edge(G,(0,X[j]),(1,Y[j]))
    return G


def ne(G):
    return sum(map(len,G.values()))//2


def sumset(ps):
    return set(map(sum,product(*ps)))


def rotate(ts,ls,i):
    assert ls[i]==0
    return ts[i+1:]+ts[:i+1], ls[i+1:]+(1,)+ls[:i]


def dyad(n):
    return n>=4 and n&(n-1)==0


def main():
    trials=rotations=0
    for ps in permutations(((5,2),(7,2),(9,4))):
        for flags in product((0,1),repeat=len(ps)-1):
            for directions in product((0,1),repeat=len(ps)):
                ts=tuple((n,n-q if rev else q) for (n,q),rev in zip(ps,directions))
                L=sumset([{q,n-q} for n,q in ts])
                expected={p+sum(flags) for p in L}
                G,a,b = chain(ts,flags)
                assert len(G)==sum(n for n,q in ts)-flags.count(0)
                assert ne(G)==sum(n for n,q in ts)+flags.count(1)
                assert lengths(G,a,b)==expected
                assert cycle_lengths(G)=={n for n,q in ts}
                trials+=1
                for i,w in enumerate(flags):
                    if w: continue
                    us,ks=rotate(ts,flags,i)
                    H,u,v=chain(us,ks)
                    assert len(H)==len(G)+1 and ne(H)==ne(G)+1
                    assert lengths(H,u,v)=={p+1 for p in expected}
                    assert cycle_lengths(H)==cycle_lengths(G)
                    J=copy_join((H,u,v),(G,a,b))
                    assert len(J)==2*len(G)+1 and ne(J)==2*ne(G)+3
                    assert cycle_lengths(J)==cycle_lengths(G)|{p+q+3 for p in expected for q in expected}
                    rotations+=1
    print(f"{trials} exact chain layouts and {rotations} independent rotation/closure controls passed")

    G,a,b=chain(((5,2),(7,2)),(0,))
    L=lengths(G,a,b)
    assert L=={4,5,7,8}
    assert not any(dyad(p+2) for p in L)
    assert all(any(dyad(p+q+s) for p in L for q in L) for s in (0,1,2,3))
    danger=[p for p in all_paths(G,a,b) if dyad(len(p))]
    assert len(danger)==1 and len(danger[0])-1==7
    fuse=[v for v in G if len(G[v])==4]
    assert len(fuse)==1 and fuse[0] in danger[0]
    k=danger[0].index(fuse[0])
    assert k>0 and k<len(danger[0])-1
    assert danger[0][k-1] in G[fuse[0]] and danger[0][k+1] in G[fuse[0]]
    print("C5+C7 toy: all offsets 0/1/2/3 hit; unique dangerous path shares both used fused sockets")


if __name__=="__main__":
    main()
