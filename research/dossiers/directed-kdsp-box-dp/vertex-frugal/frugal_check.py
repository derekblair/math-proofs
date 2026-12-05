from functools import lru_cache
from heapq import heappush,heappop
from itertools import product
from random import Random
from collections import Counter

def run(front,ends,verts,adj,es,lev,kept=None,global_v=frozenset()):
    if kept is None:kept=set(range(len(es)))
    k=len(front)
    star=[[] for _ in range(k)]
    for z,(i,j) in enumerate(es):
        star[i].append((z,j));star[j].append((z,i))
        for x in (i,j) if z in kept else ():
            assert all(lev[z][u]<=lev[z][v] for u in adj[x] for v in adj[x][u])
    owner={}
    for i in range(k):
        for x in {front[i],ends[i]}:
            if x in owner:return False
            owner[x]=i
    def val(z,v):return float('inf') if v<0 else lev[z][v]
    @lru_cache(None)
    def solve(vs,mem,global_mem):
        if max(vs)<0:return True
        # The next vertex in the strict-constraint forest is canonical.
        i=next(i for i,v in enumerate(vs)
               if v>=0 and all(val(z,v)<=val(z,vs[j]) for z,j in star[i] if z in kept))
        v=vs[i]
        if owner.get(v,i)!=i or (global_mem>>v)&1:return False
        if any((mem[z]>>v)&1 for z,_ in star[i]):return False
        for w in ([-1] if v==ends[i] else adj[i].get(v,[])):
            vm=list(vs);vm[i]=w
            mm=list(mem)
            for z,j in star[i]:
                assert z in kept
                m=min(val(z,vm[i]),val(z,vm[j]))
                if m>val(z,vs[i]):mm[z]=0
                elif v not in global_v and v in verts[j]:mm[z]|=1<<v
            if solve(tuple(vm),tuple(mm),global_mem|((1<<v) if v in global_v else 0)):return True
        return False
    return solve(tuple(front),(0,)*len(es),0)

def supports(n,arcs,term):
    adj=[[] for _ in range(n)];rev=[[] for _ in range(n)]
    for a,b,w in arcs:adj[a].append((b,w));rev[b].append((a,w))
    def dist(s,ls):
        D=[10**30]*n;D[s]=0;Q=[(0,s)]
        while Q:
            d,x=heappop(Q)
            if d!=D[x]:continue
            for y,w in ls[x]:
                if d+w<D[y]:
                    D[y]=d+w;heappush(Q,(d+w,y))
        return D
    vs=[];adj0=[];pis=[]
    for s,t in term:
        a,b=dist(s,adj),dist(t,rev);D=a[t]
        if D>=10**30:return None
        vs.append({v for v in range(n) if a[v]+b[v]==D})
        pis.append([min(x,D) for x in a])
        aa={v:[] for v in vs[-1]}
        for u,v,w in arcs:
            if a[u]+w+b[v]==D:aa[u].append(v)
        adj0.append(aa)
    return vs,adj0,pis

def forest_instance(n,arcs,term,allow_cycle=False):
    P=supports(n,arcs,term)
    if P is None:return False,0,False
    vs,adj,pis=P
    k=len(term)
    M=Counter(v for W in vs for v in W)
    multi={v for v,val in M.items() if val>=3}
    E=[(i,j) for j in range(k) for i in range(j) if (vs[i]&vs[j])-multi]
    direct=[[a-b for a,b in zip(pis[i],pis[j])] for i,j in E]
    mus=[max(Counter(d[v] for v in (vs[i]&vs[j])-multi).values()) for d,(i,j) in zip(direct,E)]
    parent=list(range(k))
    def root(x):
        while parent[x]!=x:x=parent[x]
        return x
    kept=set()
    weights=[len((vs[i]&vs[j])-multi)-mu for (i,j),mu in zip(E,mus)]
    for z in sorted(range(len(E)),key=lambda z:-weights[z]):
        i,j=E[z]
        if root(i)!=root(j):
            parent[root(i)]=root(j);kept.add(z)
    if not allow_cycle and len(kept)!=len(E):return None,0,False
    star=[[] for _ in range(k)]
    for z in kept:
        i,j=E[z];star[i].append(j);star[j].append(i)
    col=[-1]*k
    def dfs(i,parent):
        for j in star[i]:
            if j==parent:continue
            if col[j]!=-1:return False
            col[j]=1-col[i]
            if not dfs(j,i):return False
        return True
    for i in range(k):
        if col[i]==-1:
            col[i]=0
            if not dfs(i,-1):return None,0,False
    lev=[]
    for d,(i,j) in zip(direct,E):
        lev.append([-x for x in d] if col[i] else d)
    mu=max(mus,default=0)
    aa=[];front=[];ends=[]
    for i,(s,t) in enumerate(term):
        if col[i]:
            aa.append({v:[] for v in vs[i]})
            for u,nn in adj[i].items():
                for v in nn:aa[i][v].append(u)
            front.append(t);ends.append(s)
        else:
            aa.append(adj[i]);front.append(s);ends.append(t)
    global_v=multi | {v for z,(i,j) in enumerate(E) if z not in kept for v in vs[i]&vs[j]}
    return run(front,ends,vs,aa,[E[z] for z in sorted(kept)],[lev[z] for z in sorted(kept)],None,global_v),mu,bool(E)

def brute(n,arcs,term):
    P=supports(n,arcs,term)
    if P is None:return False
    V,A,pi=P
    def paths(A,s,t):
        if s==t:return [1<<s]
        return [(1<<s)|q for v in A[s] for q in paths(A,v,t)]
    return any(sum(mask.bit_count() for mask in z)==(lambda a:__import__('functools').reduce(int.__or__,a,0).bit_count())(z)
               for z in product(*(paths(a,s,t) for a,(s,t) in zip(A,term))))

def large_star(m,N,yes):
    # Level 0 s, 1 a_i, 2 strand middle, 3 c_i, 4 t.
    s=0;t=1;arcs=[];term=[(s,t)]
    a=[];p=[];c=[];idx=2
    for i in range(m):
        a.append(idx);idx+=1
        p.append(list(range(idx,idx+N)));idx+=N
        c.append(idx);idx+=1
        term.append((c[i],p[i][-1]))
    if yes:arcs.append((s,t,4))
    for i in range(m):
        arcs.extend([(s,a[i],1),(c[i],t,1),(c[i],a[i],4*N)])
        ar=[a[i]]+p[i]
        arcs.extend((x,y,2) for x,y in zip(ar,ar[1:]))
        for j in range(m):
            if i!=j:arcs.extend((a[i],z,1) for z in p[j])
            arcs.extend((z,c[j],1) for z in p[i])
    return idx,arcs,term

if __name__=='__main__':
    rg=Random(5794);checks=0;ties=0;overlap=0;yes0=0;no0=0;cyclic=0
    for rep in range(1200):
        n=rg.randrange(6,11);k=rg.randrange(2,min(n//2,4)+1)
        t=rg.sample(range(n),2*k)
        term=list(zip(t[::2],t[1::2]))
        p=rg.randrange(2,7)/10
        arcs=[(u,v,1+rg.randrange(rep%4+1)) for u in range(n) for v in range(n) if u!=v and rg.random()<p]
        z,mu,e=forest_instance(n,arcs,term)
        if z is None:
            r,_,_=forest_instance(n,arcs,term,True)
            assert r==brute(n,arcs,term),(n,arcs,term,r)
            cyclic+=1
            continue
        assert z==brute(n,arcs,term),(n,arcs,term,z)
        checks+=1;ties+=mu>=2;overlap+=e;yes0+=z;no0+=not z
    for m in [2,3,4,6]:
        for N in [2,5,16,64]:
            for yes in [False,True]:
                n,a,t=large_star(m,N,yes)
                z,mu,e=forest_instance(n,a,t)
                # Canonical centres reject other owners' terminals before exploring.
                assert z==yes and mu==1 and e
    for m in [2,3,4,6]:
        for N in [2,5,16,32]:
            n,a,t=large_star(m,N,True);z=n
            a.extend([(0,z,2),(z,1,2)])
            for c,b in t[1:]:a.extend([(c,z,3*N),(z,b,3*N)])
            q,mu,e=forest_instance(n+1,a,t)
            assert q and mu==1 and e
            supports_exact=supports(n+1,a,t)[0]
            assert all(z in W for W in supports_exact)
    print(checks,'forest-domain differential graphs;',ties,'nontrivial ties;',overlap,'overlap;',yes0,'YES',no0,'NO and 32 cyclic star controls;',cyclic,'nonforest interference controls; 16 universal-hub extensions')
