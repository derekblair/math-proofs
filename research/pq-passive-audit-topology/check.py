#!/usr/bin/env python3
from collections import Counter, deque
from itertools import combinations, product

def harary(n):
    return [tuple(sorted({(i+d)%n for d in (-2,-1,1,2,n//2)})) for i in range(n)]

def mkpaths(G,s,t,k):
    # Integer successive shortest augmenting paths in a standard vertex-split net.
    # Each list-left edge shares reverse edge by index; cost is per physical hop.
    n=len(G); E=[[] for _ in range(2*n)]
    def add(u,v,cap,cost):
        E[u].append([v,len(E[v]),cap,cost,cap])
        E[v].append([u,len(E[u])-1,0,-cost,0])
    for u in range(n):
        if u!=s and u!=t: add(2*u,2*u+1,1,0)
        if u!=t:
            for v in G[u]:
                if v!=s: add(2*u+1,2*v,1,1)
    S,T=2*s+1,2*t; cost=0
    for _ in range(k):
        d=[10**9]*len(E); d[S]=0
        p=[None]*len(E); q=deque([S]); inside={S}
        while q:
            u=q.popleft(); inside.remove(u)
            for i,(v,rev,cap,c,orig) in enumerate(E[u]):
                if cap and d[u]+c<d[v]:
                    d[v]=d[u]+c; p[v]=(u,i)
                    if v not in inside: inside.add(v);q.append(v)
        assert p[T] is not None
        cost+=d[T]; v=T
        while v!=S:
            u,i=p[v]; w,rev,*_=E[u][i]
            assert w==v
            E[u][i][2]-=1;E[v][rev][2]+=1;v=u
    edges={(u//2,v//2) for u,row in enumerate(E) if u%2
            for v,rev,cap,c,orig in row if c==1 and orig==1 and cap==0}
    paths=[]
    for j in range(k):
        cur=s; p=[s]
        while cur!=t:
            dest=min(v for u,v in edges if u==cur)
            edges.remove((cur,dest));cur=dest
            assert cur not in p
            p.append(cur)
        paths.append(p)
    assert not edges
    assert sum(len(p)-1 for p in paths)==cost
    # Independent residual optimality check via super-source Bellman-Ford:
    # no negative residual-cost cycle iff fixed-demand integral cost is optimal.
    d=[0]*len(E)
    for bound in range(len(E)):
        dirty=False
        for u,row in enumerate(E):
            for v,rev,cap,c,orig in row:
                if cap and d[u]+c<d[v]: d[v]=d[u]+c;dirty=True
        if not dirty: break
    else: raise AssertionError('negative residual cycle')
    return paths

def arc(s,t,n):
    return {(s+i)%n for i in range(t)}

def controls():
    n=64; G=harary(n)
    assert sum(map(len,G))==320
    # All two-length-two-gap forms; other deletions cannot split C_64 squared.
    for a in range(n):
        for l in range(1,31):
            left=arc(a,l,n)
            D=arc(a-2,2,n)|arc(a+l,2,n)
            assert not left&D
            right=set(range(n))-left-D
            assert len(right)==60-l
            assert all((i+32)%n in right for i in left)
    hist=Counter(); long=0; pl=[]
    for t in range(1,n):
        if t in G[0]: paths=[[0,t]]
        else: paths=mkpaths(G,0,t,5)
        internal=set()
        for p in paths:
            assert p[0]==0 and p[-1]==t and len(set(p))==len(p)
            assert all(v in G[u] for u,v in zip(p,p[1:]))
            assert internal.isdisjoint(p[1:-1])
            internal.update(p[1:-1])
        pl.extend(paths)
        c=sum(len(p)-1 for p in paths)
        long=max(long,*(len(p)-1 for p in paths))
        hist[c]+=1
    total=sum(cost*num for cost,num in hist.items())
    print('Harary edges, two-gap placements, destinations:',160,1920,63)
    print('Per-dealer fixed-path optimal hop costs:',sorted(hist.items()))
    print('Per-dealer hops, plan max individual path, aggregate bytes:',total,long,total*5*32)
    # Prescribed symmetric placement. All routings are rotations of source-zero.
    # This gives a simple valid phased upper bound with one vector per physical
    # undirected link per phase subslot, holding all hop-j packets until sent.
    hs=[Counter() for _ in range(long)]; load=Counter()
    for a in (0,13,26,39,52):
        for p in pl:
            for j,(u,v) in enumerate(zip(p,p[1:])):
                edge=tuple(sorted(((u+a)%n,(v+a)%n)))
                hs[j][edge]+=1;load[edge]+=1
    print('Specified dealer roster max edge load, phased upper:',max(load.values()),
          sum(max(h.values()) for h in hs))
    # Independent finite-additive route privacy: all 4-of-5 shares, all payloads.
    q=3; k=5; projections=0
    def shares(y):
        for prefix in product(range(q),repeat=k-1):
            yield prefix+((y-sum(prefix))%q,)
    for j in range(k):
        for y in range(q):
            assert Counter(s[:j]+s[j+1:] for s in shares(y))==Counter(product(range(q),repeat=k-1))
            projections+=1
    print('Exact virtual-channel share projections:',projections)
    cycle4_end_to_end()

def cycle4_end_to_end():
    q=5; n=4
    # Two dealers {0,1}; cycle links; each dealer's unique antipode uses
    # additive delivery over both two-hop paths. Record precisely a capture.
    policies=[(0,2,(1,3)),(1,3,(0,2))]
    codes=[tuple((a+b*x)%q for x in range(n)) for a,b in product(range(q),repeat=2)]
    for c in range(n):
        D=Counter()
        for P,Q,z0,z1 in product(codes,codes,range(q),range(q)):
            polys=(P,Q)
            see=(polys[c],(z0,z1)[c]) if c<2 else ()
            endpoint=(P[c],Q[c])
            pieces=[]
            for i,((s,d,internal),z) in enumerate(zip(policies,(z0,z1))):
                pack=(z,(polys[i][d]-z)%q)
                if c in (s,d): pieces.extend(pack)
                else: pieces.append(pack[internal.index(c)])
            out=tuple((a+b)%q for a,b in zip(P,Q))
            D[(see,endpoint,tuple(pieces),out)]+=1
        for delta in [a for a in codes if a[c]==0]:
            shift=Counter({(a,b,d,tuple((x+y)%q for x,y in zip(out,delta))):ctr
                           for (a,b,d,out),ctr in D.items()})
            assert shift==D
    print('Full observed protocol F5: 4 captures, 62500 raw executions.')

def search():
    n=64
    results=[]
    for a,b in [(1,j) for j in range(2,31)]:
        G=[tuple(sorted({(i+d)%n for d in (-a,-b,a,b,n//2)})) for i in range(n)]
        try:
            S=0; L=0; allP=[]
            for t in range(1,n):
                P=[[0,t]] if t in G[0] else mkpaths(G,0,t,5)
                assert len(set().union(*(set(p[1:-1]) for p in P)))==sum(len(p)-2 for p in P)
                for p in P:
                    assert p[0]==0 and p[-1]==t and len(set(p))==len(p)
                    assert all(v in G[u] for u,v in zip(p,p[1:]))
                allP+=P
                S+=sum(len(p)-1 for p in P)
                L=max(L,max(len(p)-1 for p in P))
            results.append((S,L,a,b))
            if b in (7,9):
                edge_load=Counter(); hs=[Counter() for _ in range(L)]
                for c in (0,13,26,39,52):
                    for p in allP:
                        for j,(u,v) in enumerate(zip(p,p[1:])):
                            e=tuple(sorted(((u+c)%n,(v+c)%n)))
                            edge_load[e]+=1; hs[j][e]+=1
                print('Alternate b, maximum edge load, phased upper:',b,max(edge_load.values()),
                      sum(max(h.values()) for h in hs))
        except AssertionError:
            print('no matched plan',a,b)
    assert len(results)==29
    assert sorted(x for x in results if x[0]<=1281)==[(1281,7,1,7),(1281,7,1,9)]
    # Normalization b=31 is C32[K2]. Removing two nonadjacent whole cells
    # leaves the two open chains as distinct, nonempty components.
    n=64; bad=[{(i+d)%n for d in (-1,1,-31,31,32)} for i in range(n)]
    D={0,32,16,48}
    A=set(range(1,16))|set(range(33,48))
    B=set(range(n))-D-A
    assert A and B and all(v not in B for u in A for v in bad[u])
    print('All 30 normalized offsets; b=31 disconnected by 4:',sorted(results))

if __name__=='__main__':
    controls()
    search()
