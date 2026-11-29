from functools import lru_cache
from random import Random
from collections import Counter
from forest_supports import supports,brute,large_star

def solve_star(n,arcs,term):
    P=supports(n,arcs,term)
    if P is None:return False,0,0
    V,E,pi=P;k=len(term)
    assert k>=1
    centers=[i for i in range(k) if all(not(V[j]&V[l]) for j in range(k) for l in range(j) if i not in (j,l))]
    if not centers:return None,0,0
    c=centers[0]
    fn,a,b=V[c],pi[c],E[c]
    inds=[i for i in range(k) if i!=c]
    D=[{v:[] for v in V[i]} for i in inds]
    lev=[[x-y for x,y in zip(a,pi[i])] for i in inds]
    mu=0
    for z,i in enumerate(inds):
        for u,U in E[i].items():
            for v in U:D[z][v].append(u)
        mu=max([mu,*Counter(lev[z][v] for v in V[i]&fn).values()])
        assert all(lev[z][u]<=lev[z][v] for u in D[z] for v in D[z][u])
        assert all(lev[z][u]<=lev[z][v] for u in b for v in b[u])
    owner={}
    for i,(s,t) in enumerate(term):
        for v in {s,t}:
            if v in owner:return False,mu,0
            owner[v]=i
    def tie(z,v):return float('inf') if v<0 else lev[z][v]
    # A leaf state (u,) is ordinary reverse sweep. A triple (u,v,w)
    # traverses plateau forward from u to v, then resumes reverse at w.
    @lru_cache(None)
    def rec(x,vs):
        if x<0 and all(f==(-1,) for f in vs):return True
        def go(z,state):
            nv=list(vs);nv[z]=state
            return rec(x,tuple(nv))
        for z,i in enumerate(inds):
            f=vs[z]
            if len(f)!=1 or f[0]<0:continue
            u=f[0]
            if tie(z,u)<tie(z,x):
                if owner.get(u,i)!=i:return False
                A=[-1] if u==term[i][0] else D[z][u]
                return any(go(z,(v,)) for v in A)
        for z,i in enumerate(inds):
            f=vs[z]
            if len(f)!=1 or f[0]<0 or x<0:continue
            v=f[0];q=tie(z,v)
            if q!=tie(z,x):continue
            for u in V[i]:
                if tie(z,u)!=q or a[u]>a[v]:continue
                A=[-1] if u==term[i][0] else [w for w in D[z][u] if tie(z,w)>q]
                if any(go(z,(u,v,w)) for w in A):return True
            return False
        for z,i in enumerate(inds):
            f=vs[z]
            if len(f)!=3:continue
            u,v,w=f;q=tie(z,u)
            assert tie(z,v)==q and tie(z,x)>=q
            if tie(z,x)>q or a[u]<=a[x]:
                if owner.get(u,i)!=i or u==x:return False
                if u==v:return go(z,(w,))
                return any(go(z,(u2,v,w)) for u2 in E[i][u] if tie(z,u2)==q and a[u2]<=a[v])
        assert x>=0
        if owner.get(x,c)!=c:return False
        return any(rec(y,vs) for y in ([-1] if x==term[c][1] else b[x]))
    ans=rec(term[c][0],tuple((term[i][1],) for i in inds))
    return ans,mu,rec.cache_info().currsize

def tied_star(m,N,yes):
    # Change centre distances on the long leaf strands to match
    # leaf increments while preserving a large cyclic support union.
    n=2+m*(N+2);arcs=[];term=[(0,1)]
    starts=[];ends=[];rows=[];hh=[]
    for i in range(m):
        a=2+i*(N+2);p=list(range(a+1,a+N+1));c=a+N+1
        starts.append(a);ends.append(p[-1]);rows.append(p);hh.append(c)
        term.append((c,p[-1]))
        arcs.extend([(0,a,1),(c,1,1),(c,a,4*N)])
        A=[a]+p;arcs.extend((u,v,1) for u,v in zip(A,A[1:]))
    if yes:arcs.append((0,1,N+3))
    for i in range(m):
        for j in range(m):
            if i!=j:arcs.extend((starts[i],v,x+1) for x,v in enumerate(rows[j]))
            arcs.append((ends[i],hh[j],1))
    return n,arcs,term

if __name__=='__main__':
    r=Random(2899);out=Counter()
    for rep in range(3500):
        n=r.randrange(6,11);k=r.randrange(2,min(n//2,4)+1);v=r.sample(range(n),2*k)
        term=list(zip(v[::2],v[1::2]));p=r.randrange(2,7)/10
        arcs=[(u,v,1+r.randrange(rep%5+1)) for u in range(n) for v in range(n) if u!=v and r.random()<p]
        ans,mu,states=solve_star(n,arcs,term)
        if ans is None:continue
        assert ans==brute(n,arcs,term),(n,arcs,term,ans)
        out['case']+=1;out['tie']+=(mu>=2);out['yes']+=ans
    for m in [2,3,4]:
        for N in [3,5,26]:
            for yes in (False,True):
                n,a,t=large_star(m,N,yes)
                assert solve_star(n,a,t)[0]==yes
    for m in [2,3,4]:
        for N in [3,7,30]:
            for yes in (False,True):
                n,a,t=tied_star(m,N,yes)
                ans,mu,states=solve_star(n,a,t)
                assert ans==yes and mu==N+1,(ans,mu,yes,N)
    print(dict(out),'and 18 high-tie plus 18 low-tie cyclic stars')
