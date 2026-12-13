#!/usr/bin/env python3
"""Literal tests of the integral rails, connector inequalities, and lifts."""
from collections import deque
from itertools import combinations, permutations, product
from random import Random
from heapq import heappop, heappush

def make_graph(pairs,w,rng):
    n=len(pairs)
    adj=[{} for _ in pairs]
    where=[[] for _ in range(w)]
    last=[None]*w
    bits=[rng.randrange(2) for _ in range(w)]
    for v,(i,j) in enumerate(pairs):
        ii,jj=(1-bits[i],1-bits[j])
        if last[i] is not None and last[i]==last[j]:
            return None
        for a,t in [(i,ii),(j,jj)]:
            where[a].append(v)
            if (u:=last[a]) is not None:
                adj[v][u]=t
                adj[u][v]=1-t
            last[a]=v
        out=[1-ii,1-jj]
        rng.shuffle(out)
        bits[i],bits[j]=out
    return adj,where

def flow(adj,where):
    n=len(adj); src=2*n; snk=src+1
    g=[[] for _ in range(snk+1)]
    saved=[[] for _ in g]
    def add(u,v,c,w):
        e=[v,len(g[v]),c,w]
        g[u].append(e)
        g[v].append([u,len(g[u])-1,0,-w])
        saved[u].append((e,c))
    for u in range(n):
        add(2*u,2*u+1,1,-1)
        for v in adj[u]:
            if u<v: add(2*u+1,2*v,2,0)
    for wire in where:
        add(src,2*wire[0],2,0);add(2*wire[-1]+1,snk,2,0)
    pot=[0]*len(g)
    for step in range(2):
        inf=10*n
        dist=[inf]*len(g); par=[None]*len(g)
        dist[src]=0
        if step==0:
            for u in [src,*range(2*n),snk]:
                if dist[u]==inf:continue
                for i,(v,j,c,w) in enumerate(g[u]):
                    if c and dist[u]+w<dist[v]:
                        dist[v]=dist[u]+w;par[v]=(u,i)
            assert all(x<inf for x in dist)
            pot=dist
        else:
            q=[(0,src)]
            while q:
                cur,u=heappop(q)
                if dist[u]!=cur:continue
                for i,(v,j,c,w) in enumerate(g[u]):
                    if not c:continue
                    r=w+pot[u]-pot[v]
                    assert r>=0
                    if cur+r<dist[v]:
                        dist[v]=cur+r;par[v]=(u,i)
                        heappush(q,(dist[v],v))
        assert par[snk] is not None
        v=snk
        while v!=src:
            u,i=par[v]
            e=g[u][i]
            e[2]-=1
            g[v][e[1]][2]+=1
            v=u
    used=[[e[0] for e,c in row for _ in range(c-e[2])] for row in saved]
    rails=[]
    for _ in range(2):
        path=[]; u=src
        while u!=snk:
            u=used[u].pop()
            if u<2*n and u%2==0:path.append(u//2)
        rails.append(path)
    return rails

def connect(adj,rail1,rail2,lo,hi):
    s=[i for i in rail1 if lo<=i<hi]
    target={i for i in rail2 if lo<=i<hi}
    assert s and target
    q=deque(s); prev=dict.fromkeys(s)
    while q:
        u=q.popleft()
        if u in target:
            p=[u]
            while (u:=prev[u]) is not None:p.append(u)
            return p[::-1]
        for v in adj[u]:
            if lo<=v<hi and v not in prev:
                prev[v]=u;q.append(v)
    raise AssertionError('disconnected window')

def literal_lift(adj,vs,power):
    used=len(vs)
    assert len(set(vs))==used
    active=[bool(adj[u][vs[i-1]] or adj[u][vs[(i+1)%used]]) for i,u in enumerate(vs)]
    q=sum(active); lo=used+q;hi=used+2*q
    assert used<=2*q
    if power is None:return lo,hi
    assert lo<=power<=hi
    extra=power-lo; route=[]; graph=set()
    def port(u,v):
        slots=sorted(k for k,b in adj[u].items() if b)
        return 1+slots.index(v) if adj[u][v] else 0
    for i,u in enumerate(vs):
        v=vs[(i+1)%used]
        aa,bb=port(u,vs[i-1]),port(u,v)
        graph.add(frozenset(((u,bb),(v,port(v,u)))))
        graph.update(frozenset(((u,a),(u,b))) for a,b in combinations(range(3),2))
        route.append((u,aa))
        if aa!=bb:
            if extra:
                route.append((u,3-aa-bb));extra-=1
            route.append((u,bb))
    assert not extra and len(route)==len(set(route))==power
    assert all(frozenset((route[i-1],x)) in graph for i,x in enumerate(route))

def make_word(w,n,rng):
    pairs=list(combinations(range(w),2))
    order=[]; last=[None]*w
    while len(order)<n:
        pool=pairs[:]
        while pool and len(order)<n:
            candidates=[(i,j) for i,j in pool if last[i] is None or last[i]!=last[j]]
            if not candidates: return None
            i,j=rng.choice(candidates)
            last[i]=last[j]=len(order)
            order.append((i,j));pool.remove((i,j))
    return order

def verify(w,L,n,rng,full):
    for attempt in range(200):
        word=make_word(w,n,rng)
        if word is not None: break
    else: raise AssertionError('fixture generation')
    adj,where=make_graph(word,w,rng)
    assert all(j-i<=L for wire in where for i,j in zip(wire,wire[1:]))
    p,q=flow(adj,where)
    assert not set(p)&set(q) and (len(p)+len(q))*w>=4*n
    a={v:i for i,v in enumerate(p)}
    b={v:i for i,v in enumerate(q)}
    c0=connect(adj,p,q,L,2*L)
    intervals=[]; lastseg=0; found=None; first=None
    eligible=0
    for j in range(1,(n-3*L)//(2*L)+1):
        lo=L+2*L*j
        c=connect(adj,p,q,lo,lo+L)
        aa=p[a[c0[0]]:a[c[0]]+1];bb=q[b[c0[-1]]:b[c[-1]]+1]
        seg=len(aa)+len(bb)-2
        assert 0<seg-lastseg<6*L
        lastseg=seg
        cyc=aa+c[1:-1]+bb[::-1]+c0[-2:0:-1]
        left,right=literal_lift(adj,cyc,None)
        if seg>=48*L:
            if first is None:
                first=(seg,len(cyc),left)
                assert first[0]<54*L and first[1]<56*L and first[2]<112*L
            if intervals:
                pl,pr=intervals[-1]
                assert abs(left-pl)<24*L and max(pl,left)<=min(pr,right)
            intervals.append((left,right))
            eligible=1<<(first[2]-1).bit_length()
            if left<=eligible<=right:
                literal_lift(adj,cyc,eligible);found=eligible
    assert lastseg>=len(p)+len(q)-10*L-2
    if full:
        assert lastseg>240*L and found and found<224*L
    return n,len(p)+len(q),found,len(intervals)

if __name__=='__main__':
    rng=Random(62563)
    ct=0
    for word in product(tuple(combinations(range(3),2)),repeat=4):
        gg=make_graph(word,3,rng)
        if gg is None:continue
        adj,_=gg
        if sum(map(len,adj))!=10:continue
        cs=next(p for p in permutations(range(4)) if all(p[i-1] in adj[v] for i,v in enumerate(p)))
        literal_lift(adj,cs,8);ct+=1
    print('Three-wire labelled first-four words with literal C8 lifts:',ct,flush=True)
    for w in (4,5,6,8,10):
        total=0
        for _ in range(6):
            L=w*(w-1);m,vis,power,nint=verify(w,L,24*w*L,rng,False)
            total+=m
        print('Widths',w,'six reduced-density fixtures, total events',total,flush=True)
    w=4;L=16
    print('Full constants fixture (events, visits, lifted dyadic, intervals):',
          verify(w,L,128*w*L,rng,True),flush=True)
