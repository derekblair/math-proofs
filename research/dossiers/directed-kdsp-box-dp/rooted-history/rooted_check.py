from collections import Counter
from functools import lru_cache
from random import Random
from sys import setrecursionlimit
from forest_supports import supports, brute
from pure_check import slack_ranks
from tree_check import tied_tree

DONE=(-1,)
INF=float('inf')

from itertools import product

def admissible(p, H, owners):
    for i,j in enumerate(p):
        if j>=0 and j not in H[i]:return False
    for i in range(len(p)):
        cur=i;seen=set()
        while cur>=0:
            if cur in seen:return False
            seen.add(cur);cur=p[cur]
    # A rooted path of two edges cannot lie entirely in one ownership set.
    for O in owners:
        for a in O:
            b=p[a]
            if b>=0 and b in O and p[b] in O:return False
    return True

def best_forest(H,owners):
    W=Counter(O for O in owners if len(O)==2)
    def saved(p):
        return sum(W[tuple(sorted((i,j)))] for i,j in enumerate(p) if j>=0)
    return max((p for p in product(*[(-1,*R) for R in H]) if admissible(p,H,owners)),
               key=saved)

def solve(n, arcs, terms, forest=None):
    P=supports(n,arcs,terms)
    if P is None:return False,0,0
    V,E,pi=P;k=len(terms)
    rank=slack_ranks(n,arcs,V,E,pi)
    real=[[j for j in range(k) if j!=i and V[i]&V[j]] for i in range(k)]
    owners=[tuple(i for i in range(k) if v in V[i]) for v in range(n)]
    if forest is None:
        forest=best_forest(real,owners)
    assert admissible(forest,real,owners)
    H=[[j for j in real[i] if forest[j]==i or forest[i]==j] for i in range(k)]
    marks={v for v,b in enumerate(owners) if
           len(b)>=3 or (len(b)==2 and b[1] not in H[b[0]])}
    bit={v:1<<i for i,v in enumerate(sorted(marks))}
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
        r0=next(i for i in C if forest[i]<0)
        q=[r0];o0={r0:1}
        for i in q:
            for j in H[i]:
                if j!=forest[i]:q.append(j);o0[j]=-o0[i]
        assert set(q)==C
        roots.append(r0);orient.update(o0);par.update({i:forest[i] for i in C})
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
    def visit(F, mask):
        if all(f==DONE for f in F):return True
        def update(i,f,c=mask):
            a=list(F);a[i]=f;return visit(tuple(a),c)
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
        if mask & bit.get(u,0):return False
        consumed=mask | bit.get(u,0)
        for j in H[i]:
            if F[j]!=DONE and F[j][0]==u:return False
        if len(f)==1:
            return any(update(i,(v,),consumed) for v in ([-1] if u==stop[i] else adj[i][u]))
        j=par[i];_,v,w=f
        if u==v:return update(i,(w,),consumed)
        a=levels[i,j];c=a[u];score=lambda x:orient[j]*pi[j][x]
        return any(update(i,(u2,v,w),consumed) for u2 in rev[i][u] if a[u2]==c and score(u2)<=score(v))
    ans=visit(tuple((u,) for u in starts),0)
    return ans,len(marks),visit.cache_info().currsize


def add_last_hub(n,arcs,term,owners, forced=()):
    z=n;last=list(term);a=list(arcs)
    for i in owners:
        s,t=last[i];n+=1
        a.extend([(t,z,1),(z,n,1)])
        if i not in forced:a.append((t,n,2))
        last[i]=(s,n)
    return n+1,a,last

if __name__=='__main__':
    setrecursionlimit(40_000);r=Random(41661);stats=Counter()
    for rep in range(3600):
        n=r.randrange(6,14);k=r.randrange(2,min(n//2,5)+1);v=r.sample(range(n),2*k)
        t=list(zip(v[::2],v[1::2])); p=r.randrange(2,8)/10
        a=[(u,v,1+r.randrange(1+rep%6)) for u in range(n) for v in range(n) if u!=v and r.random()<p]
        ans,b,_=solve(n,a,t)
        assert ans==brute(n,a,t),(t,a,ans)
        stats['cases']+=1;stats['yes']+=ans;stats['budget_nonzero']+=b>0
    print(dict(stats))
    for k in (4,6,10,15):
      for length in (2,7,15):
       for fail in (False,True):
        n,a,t=tied_tree(k,[(i,i+1) for i in range(k-1)],length)
        n,a,t=add_last_hub(n,a,t,(0,k-1),(0,k-1) if fail else ())
        P,E,pi=supports(n,a,t)
        observed={(i,j):P[i]&P[j] for i in range(k) for j in range(i+1,k) if P[i]&P[j]}
        assert set(observed)=={(i,i+1) for i in range(k-1)}|{(0,k-1)}
        assert len(observed[0,k-1])==1
        assert all(max(Counter(pi[i][v]-pi[i+1][v] for v in observed[i,i+1]).values())>=length for i in range(k-1))
        ans,B,_=solve(n,a,t,(-1,*range(k-1)))
        assert B==1 and ans==(not fail)
        if k<=6:assert solve(n,a,t)[:2]==(brute(n,a,t),1)
    for k in (5,7,11):
      for length in (3,9):
       for fail in (False,True):
        n,a,t=tied_tree(k,[(i,i+1) for i in range(k-1)],length)
        n,a,t=add_last_hub(n,a,t,(0,2,4),(0,2) if fail else ())
        P,E,pi=supports(n,a,t);marks=[v for v in range(n) if sum(v in O for O in P)>=3]
        assert len(marks)==1 and all(marks[0] in P[i] for i in (0,2,4))
        x,B,_=solve(n,a,t,(-1,*range(k-1)))
        assert B==1 and x==(not fail)
        if k<=7:assert solve(n,a,t)[:2]==(brute(n,a,t),1)
    print('24 cycle-overlap and 12 triple-owned-site fixtures; each uses one bit')
