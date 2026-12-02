#!/usr/bin/env python3
"""Light independent bounded controls for weighted sockets and rooted parity."""
from itertools import combinations, product
from collections import defaultdict

def add(G,x,y):
    if x!=y:
        G[x].add(y); G[y].add(x)

def path(G,x,y,l,prefix):
    p=[x]+[f'{prefix}/{i}' for i in range(1,l)]+[y]
    for a,b in zip(p,p[1:]):add(G,a,b)
    return p

def paths(G,a,b):
    def walk(P,s):
        if P[-1]==b:return [P]
        return [q for w in G[P[-1]]-s for q in walk(P+[w],s|{w})]
    return walk([a],{a})

def cycles(G):
    idx={v:i for i,v in enumerate(G)}
    ans=set()
    for a in G:
        def dfs(P,s):
            if len(P)>=3 and a in G[P[-1]] and idx[P[1]]<idx[P[-1]]:
                ans.add(len(P))
            for b in G[P[-1]]-s:
                if idx[b]>idx[a]:
                    dfs(P+[b],s|{b})
        dfs([a],{a})
    return ans

def connected(G):
    if not G:return False
    S=set();todo=[next(iter(G))]
    while todo:
        x=todo.pop()
        if x in S:continue
        S.add(x);todo.extend(G[x]-S)
    return len(S)==len(G)

def rm(G,v):
    return {x:Y-{v} for x,Y in G.items() if x!=v}

def is_bip(G):
    col={}
    for v in G:
        if v in col:continue
        todo=[v];col[v]=0
        while todo:
            x=todo.pop()
            for y in G[x]:
                if y in col:
                    if col[y]==col[x]:return False
                else:
                    col[y]=1-col[x];todo.append(y)
    return True

def quotient(G, matching, flag):
    f={v:v for v in G}
    for (x,y),d in zip(matching,flag):
        if not d:f[y]=x
    R=defaultdict(set)
    for x in G:R[f[x]]
    for x,ys in G.items():
        for y in ys:add(R,f[x],f[y])
    for (x,y),d in zip(matching,flag):
        if d:add(R,x,y)
    return R,f

def predicted(G,M,flag,f):
    ls=set()
    # Old cycles with no jump are those that survive as simple cycles.
    for a in G:
        def walk(P,S):
            if len(P)>=3 and a in G[P[-1]] and len(set(map(f.get,P)))==len(P):
                ls.add(len(P))
            for v in G[P[-1]]-S:walk(P+[v],S|{v})
        walk([a],{a})
    for (x,y),d in zip(M,flag):
        for P in paths(G,x,y):
            if len(set(map(f.get,P)))==len(P)-(not d):
                ell=len(P)-1+d
                if ell>=3:ls.add(ell)
    (x,y),(u,v)=M
    for A,B in [((x,u),(y,v)),((x,v),(u,y))]:
        for P in paths(G,*A):
            for Q in paths(G,*B):
                if not set(P)&set(Q):
                    ell=len(P)+len(Q)-2+sum(flag)
                    if ell>=3:ls.add(ell)
    return ls

def weighted():
    n=0
    for typ in ('local','cross','straight','double-local-edge','mixed-network'):
        for l,r in product((2,3,4),repeat=2):
            G=defaultdict(set)
            q=[("x","u"),("y","v")] if typ in ('local','double-local-edge','mixed-network') else ([("x","v"),("u","y")] if typ=='cross' else [("x","y"),("u","v")])
            for j,((a,b),ell) in enumerate(zip(q,(l,r))):
                path(G,a,b,1 if typ=='double-local-edge' else ell,str(j))
            if typ in ('local','mixed-network'):
                path(G,'x','y',3,'connector')
            for flags in product((0,1),repeat=2):
                M=[('x','y'),('u','v')]
                expected=not any(y in G[x] for x,y in M)
                assert expected  # all-edge matching is legal in this synthetic check
                R,f=quotient(G,M,flags)
                assert cycles(R)==predicted(G,M,flags,f), (typ,l,r,flags,cycles(R),predicted(G,M,flags,f))
                n+=1
    print(f'{n} exact weighted cycle-spectrum controls, including duplicate local-edge collapse')

def parity():
    qual=0
    for n in (4,5):
        E=list(combinations(range(n),2))
        for mask in range(1<<len(E)):
            G={x:set() for x in range(n)}
            for i,(x,y) in enumerate(E):
                if (mask>>i)&1:add(G,x,y)
            if not connected(G) or any(not connected(rm(G,v)) for v in G):continue
            for v in G:
                if len(G[v])!=2:continue
                H=rm(G,v)
                if is_bip(H):continue
                x,y=G[v]
                assert {len(P)%2 for P in paths(H,x,y)}=={0,1}
                qual+=1
    print(f'{qual} local nonbipartite-port-deletion parity controls through order five')

if __name__=='__main__':
    weighted()
    parity()
