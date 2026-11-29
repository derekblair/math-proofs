from collections import Counter
from functools import lru_cache
from random import Random
from sys import setrecursionlimit
from forest_supports import supports, brute
from tree_check import tied_tree

DONE=(-1,)
INF=float('inf')

def slack_ranks(n, arcs, V, E, pi):
    # Build the capped-distance tight DAG with the entire support contracted.
    rr=[]
    for vertices, es, d in zip(V,E,pi):
        bar=lambda v:n if v in vertices else v
        A={bar(v):set() for v in range(n)}
        for u,v,w in arcs:
            if d[v]-d[u]!=w:continue
            if bar(u)==bar(v):
                assert u in vertices and v in es[u]
            else:A[bar(u)].add(bar(v))
        indeg={v:0 for v in A}
        for S in A.values():
            for v in S:indeg[v]+=1
        topo=[v for v in A if indeg[v]==0]
        for u in topo:
            for v in A[u]:
                indeg[v]-=1
                if indeg[v]==0:topo.append(v)
        assert len(topo)==len(A)
        rank={u:i for i,u in enumerate(topo)}
        rr.append([rank[n]-rank[bar(v)] for v in range(n)])
    return rr

def solve(n, arcs, terms, lex=True):
    P=supports(n,arcs,terms)
    if P is None:return False,0
    V,E,pi=P;k=len(terms)
    rank=slack_ranks(n,arcs,V,E,pi) if lex else [[0]*n for _ in terms]
    H=[[j for j in range(k) if j!=i and V[i]&V[j]] for i in range(k)]
    seen=set(); roots=[]; orient={}; par={}
    L={}; shared={}
    for i in range(k):
        for j in H[i]:
            if j>i:
                d=[(pi[i][v]-pi[j][v],rank[i][v]-rank[j][v]) for v in range(n)]
                L[i,j]=d;L[j,i]=[(-a,-b) for a,b in d]
    for r in range(k):
        if r in seen:continue
        Q=[r];C={r};par0={r:-1}
        for i in Q:
            for j in H[i]:
                if j not in C:C.add(j);Q.append(j);par0[j]=i
        if sum(len(H[i]) for i in C)!=2*(len(C)-1):return None,0
        seen|=C
        def pure_parent(i,p):
            D=L[i,p]; S={D[v] for v in V[i]&V[p]}
            for h in H[i]:
                if h==p:continue
                A=L[i,h];T={A[v] for v in V[i]&V[h]}
                if any(D[v] in S and A[v] in T for v in V[i]):return False
            return True
        found=False
        for r0 in sorted(C):
            q=[r0];p0={r0:-1};o0={r0:1}
            for i in q:
                for j in H[i]:
                    if j==p0[i]:continue
                    q.append(j);p0[j]=i;o0[j]=-o0[i]
            if all(pure_parent(i,p0[i]) for i in q if i!=r0):
                found=True;roots.append(r0);orient.update(o0);par.update(p0);break
        if not found:
            assert not lex
            return None,0
    adj=[];rev=[];starts=[];stop=[]
    for i,(s,t) in enumerate(terms):
        F={v:set(E[i][v]) for v in V[i]};B={v:set() for v in V[i]}
        for u in F:
            for v in F[u]:B[v].add(u)
        if orient[i]==1:adj.append(F);rev.append(B);starts.append(s);stop.append(t)
        else:adj.append(B);rev.append(F);starts.append(t);stop.append(s)
    levels={};match={}
    for j in range(k):
        i=par[j]
        if i<0:continue
        a=[(orient[i]*v,orient[i]*z) for v,z in L[i,j]]
        levels[i,j]=a;levels[j,i]=a
        b={a[v] for v in V[i]&V[j]}
        match[i,j]=b;match[j,i]=b
        assert all(a[u]<=a[v] for p in (i,j) for u in adj[p] for v in adj[p][u])

    def virtual(f):return f[1] if len(f)==3 else f[0]
    @lru_cache(None)
    def visit(F):
        if all(f==DONE for f in F):return True
        def update(i,f):
            a=list(F);a[i]=f;return visit(tuple(a))
        # Activation (no token consumption) comes first.
        for j in range(k):
            i=par[j]
            if i<0 or F[i]==DONE or F[j]==DONE or len(F[j])==3:continue
            x,y=virtual(F[i]),F[j][0];a=levels[i,j];c=a[x]
            if c!=a[y] or c not in match[i,j]:continue
            assert len(F[i])==1
            score=lambda x:orient[i]*pi[i][x]
            for u in V[j]:
                if a[u]!=c or score(u)>score(y):continue
                W=[-1] if u==stop[j] else [w for w in adj[j][u] if a[w]>c]
                if any(update(j,(u,y,w)) for w in W):return True
            return False

        avail=[f!=DONE for f in F]
        for j in range(k):
            i=par[j]
            if i<0 or F[i]==DONE or F[j]==DONE:continue
            x,y=virtual(F[i]),virtual(F[j]);a=levels[i,j]
            if a[x]<a[y]:avail[j]=False;continue
            if a[x]>a[y]:avail[i]=False;continue
            if a[x] not in match[i,j]:continue
            assert len(F[i])==1 and len(F[j])==3
            u=F[j][0]
            sx,sy=orient[i]*pi[i][x],orient[i]*pi[i][u]
            if sx<sy:avail[j]=False
            if sy<sx:avail[i]=False
        assert any(avail)
        # Fixed eligible token is enough by disjoint-path completeness.
        i=avail.index(True);f=F[i];u=f[0]
        for j in H[i]:
            if F[j]!=DONE and F[j][0]==u:return False
        if len(f)==1:
            return any(update(i,(v,)) for v in ([-1] if u==stop[i] else adj[i][u]))
        j=par[i];_,v,w=f
        if u==v:return update(i,(w,))
        a=levels[i,j];c=a[u];score=lambda x:orient[j]*pi[j][x]
        return any(update(i,(u2,v,w)) for u2 in rev[i][u] if a[u2]==c and score(u2)<=score(v))
    ans=visit(tuple((u,) for u in starts))
    return ans,visit.cache_info().currsize

if __name__=='__main__':
    setrecursionlimit(40_000)
    r=Random(46333); tally=Counter()
    for rep in range(6000):
        n=r.randrange(7,17);k=r.randrange(2,min(7,n//2)+1);v=r.sample(range(n),2*k)
        terms=list(zip(v[::2],v[1::2]));p=r.randrange(2,8)/10
        arcs=[(u,v,1+r.randrange(1+rep%6)) for u in range(n) for v in range(n) if u!=v and r.random()<p]
        a,s=solve(n,arcs,terms)
        if a is None:tally['outside']+=1;continue
        assert a==brute(n,arcs,terms),(arcs,terms,a)
        tally['cases']+=1;tally['yes']+=a
    print(dict(tally))
    checked=0; vast=0; separated=0
    for k in (4,7,12,20):
      for length in (2,6,12):
       for blocked in (None,k//2):
        n,arcs,terms=tied_tree(k,[(i,i+1) for i in range(k-1)],length,blocked)
        V,E,pi=supports(n,arcs,terms)
        for i in range(k):
            for j in range(i+1,k): assert bool(V[i]&V[j])==(j==i+1)
        for i in range(k-1):
            ties=Counter(pi[i][v]-pi[i+1][v] for v in V[i]&V[i+1])
            assert max(ties.values())>=length
        # The fixture's exact YES/NO property also follows by the crossed-port argument.
        ans,states=solve(n,arcs,terms)
        assert ans==(blocked is None),(k,length,blocked,ans,states)
        if solve(n,arcs,terms,lex=False)[0] is None:separated+=1
        if k<=7:assert ans==brute(n,arcs,terms)
        else:vast+=1
        checked+=1
    print(checked,'unbounded-radius cross-port cyclic fixtures;',vast,'large analytical controls;',separated,'outside old level-purity rule')
