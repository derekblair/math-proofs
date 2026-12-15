#!/usr/bin/env python3
"""Literal base replay; high-girth degree completion is analytic."""
from itertools import product

def add(G,a,b):
    assert a != b
    if a not in G: G[a]=set()
    if b not in G: G[b]=set()
    assert b not in G[a]
    G[a].add(b); G[b].add(a)

def remove(G,a,b):
    G[a].remove(b);G[b].remove(a)

def path(G,a,b,n):
    inds=[a]
    for _ in range(n-1):
        x=max(G,default=-1)+1
        G[x]=set();inds.append(x)
    inds.append(b)
    for x,y in zip(inds,inds[1:]):add(G,x,y)
    return inds

def fresh(G):
    v=max(G,default=-1)+1;G[v]=set();return v

def copy_into(G,H):
    m={v:fresh(G) for v in H}
    for v in H:
        for u in H[v]:
            if v<u:add(G,m[v],m[u])
    return m

def paths(G,a,b):
    def go(v,seen):
        if v==b:
            yield len(seen)-1
            return
        for u in G[v]-seen:
            yield from go(u,seen|{u})
    return set(go(a,{a}))

def cycles(G):
    out=set()
    for origin in G:
        def go(v,seen):
            if len(seen)>=3 and origin in G[v]:out.add(len(seen))
            for u in G[v]-seen:
                if u>origin:go(u,seen|{u})
        go(origin,{origin})
    return out

def bridges(G):
    out=set()
    for a,b in [(a,b) for a in G for b in G[a] if a<b]:
        remove(G,a,b)
        if not paths(G,a,b):out.add((a,b))
        add(G,a,b)
    return out

def dyadic(xs):
    return {x for x in xs if x>=4 and x&(x-1)==0}

A={0:set(),1:set()};path(A,0,1,2);path(A,0,1,3)
B={0:set(),1:set()};path(B,0,1,6);q=path(B,0,1,7);path(B,q[2],q[3],6)
assert paths(A,0,1)=={2,3} and cycles(A)=={5}
assert paths(B,0,1)=={6,7,12} and cycles(B)=={7,13,18}
for F,p in [(A,4),(B,8)]:
    E={u:set(vs) for u,vs in F.items()}; add(E,0,1)
    D={u:set(vs) for u,vs in F.items()};z=fresh(D);add(D,0,z);add(D,1,z)
    assert dyadic(cycles(E))=={p} and dyadic(cycles(D))=={p}
print('proper blocks:', sorted(paths(A,0,1)), sorted(paths(B,0,1)), 'both closure modes witness 4 and 8')

C={}; a=copy_into(C,A); b=copy_into(C,B);add(C,a[1],b[0])
a,b=a[0],b[1]
S={t+1 for t in paths(C,a,b)}
assert S=={10,11,12,16,17}
L=cycles(C)
U={}; m=copy_into(U,C); n=copy_into(U,C)
add(U,m[a],n[a]);add(U,m[b],n[b])
assert cycles(U)==L|{x+y for x,y in product(S,S)} and dyadic(cycles(U))=={32}

shore={};f=copy_into(shore,C);z=fresh(shore);add(shore,f[a],z);add(shore,f[b],z)
assert not bridges(shore) and cycles(shore)==L|{x+1 for x in S}
T={};m=copy_into(T,shore);n=copy_into(T,shore);add(T,m[z],n[z])
assert bridges(T)=={(m[z],n[z])} and not dyadic(cycles(T))
print('full shifted spectrum:', sorted(S), 'full mirrored closure dyadics:', sorted(dyadic(cycles(U))))
remove(T,m[z],m[f[a]]);remove(T,n[z],n[f[a]])
add(T,m[z],n[f[a]]);add(T,n[z],m[f[a]])
expected=L|{x+2 for x in S}|{x+y+2 for x,y in product(S,S)}
assert cycles(T)==expected and not dyadic(expected) and not bridges(T)
print('twisted bridgeless cycle lengths:', sorted(expected), 'dyadics:', sorted(dyadic(expected)))
