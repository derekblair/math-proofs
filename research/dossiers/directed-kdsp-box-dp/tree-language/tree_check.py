"""Finite-state tree extension; no external dependencies.
Run with ../star-plateau-sweep on PYTHONPATH.
"""
from collections import deque, Counter
from itertools import product
from functools import lru_cache
from random import Random
from forest_supports import supports, brute

DONE = (-1,)

def relation(parent, child, childNFA, E, pi, term):
    loc, starts, finals, nxt = childNFA
    prev = [[] for _ in loc]
    for v, D in enumerate(nxt):
        for u in D: prev[u].append(v)
    a,b = pi[parent],pi[child]
    lev = [x-y for x,y in zip(a,b)]
    slots = {}
    for u,v in enumerate(loc): slots.setdefault(lev[v], []).append(u)
    s,t = term[parent]
    @lru_cache(None)
    def local(x, f):
        # Returns configurations where the parent is allowed to consume x.
        # x=-1 asks whether child can finish; it has no further parent collision.
        if f == DONE: return (DONE,)
        u, = f[:1]; y=loc[u]; c=lev[y]
        parentlevel = lev[x] if x>=0 else float('inf')
        def step_many(fs):
            return tuple(set(z for g in fs for z in local(x,g)))
        if len(f)==1:
            if c<parentlevel:
                fs = ([DONE] if u in starts else [])+[(v,) for v in prev[u]]
                return step_many(fs)
            if c>parentlevel: return (f,)
            def open_phase():
                for last in slots[c]:
                    if a[loc[last]]>a[y]: continue
                    for resume in ([-1] if last in starts else []) + [v for v in prev[last] if lev[loc[v]]>c]:
                        yield (last,u,resume)
            return step_many(open_phase())
        _,stop,resume=f
        assert c<=parentlevel
        if c==parentlevel and a[y]>a[x]: return (f,)
        if y==x: return ()
        if u==stop: return local(x,(resume,))
        return step_many((u2,stop,resume) for u2 in nxt[u] if lev[loc[u2]]==c and a[loc[u2]]<=a[loc[stop]])

    @lru_cache(None)
    def advance(x,f):
        if x<0: return ()
        return tuple(g for g in local(x,f) if g==DONE or loc[g[0]]!=x)

    @lru_cache(None)
    def accept(f): return any(DONE in local(-1,g) for g in advance(t,f))
    return tuple((u,) for u in finals), advance, accept

def automaton(i, par, H, E, pi, term):
    children=[(j,automaton(j,i,H,E,pi,term)) for j in H[i] if j!=par]
    R=[relation(i,j,A,E,pi,term) for j,A in children]
    s,t=term[i]
    small = product(*(starts for starts,_,_ in R))
    d={}; Q=[]; nxt=[]; loc=[]; finals=set()
    def intern(x,f):
        k=(x,f)
        if k not in d:
            d[k]=len(Q);Q.append(k);nxt.append([]);loc.append(x)
        return d[k]
    starts={intern(s,f) for f in small}
    for index,(x,f) in enumerate(Q):
        if x==t:
            if all(accept(g) for (_,_,accept),g in zip(R,f)):finals.add(index)
            continue
        for nf in product(*(advance(x,g) for (_,advance,_),g in zip(R,f))):
            for y in E[i][x]:
                nxt[index].append(intern(y,nf))
    return loc, starts, finals, nxt

def solve_tree(n, arcs, term):
    P=supports(n,arcs,term)
    if P is None:return False,0,0
    V,E,pi=P;k=len(term)
    H=[[j for j in range(k) if i!=j and V[i]&V[j]] for i in range(k)]
    unseen=set(range(k)); comps=[]
    while unseen:
        u=min(unseen);Q=[u];S={u}
        for i in Q:
            for j in H[i]:
                if j not in S:S.add(j);Q.append(j)
        if sum(len(H[i]) for i in S)!=2*(len(S)-1):return None,0,0
        unseen-=S
        def weighted(i,p):return 1+3*sum(weighted(j,i) for j in H[i] if j!=p)
        comps.append((min(S,key=lambda i:weighted(i,-1)),len(S)))
    ans=True;states=0
    for i,_ in comps:
        loc,I,F,A=automaton(i,-1,H,E,pi,term)
        ans &= bool(F)
        states+=len(loc)
    return ans,max((sz for _,sz in comps),default=0),states

if __name__=='__main__':
    r=Random(50902);out=Counter()
    for rep in range(4800):
        n=r.randrange(7,15); k=r.randrange(2,min(n//2,6)+1)
        v=r.sample(range(n),2*k);term=list(zip(v[::2],v[1::2]))
        p=r.randrange(2,8)/10
        arcs=[(u,v,1+r.randrange(rep%5+1)) for u in range(n) for v in range(n) if u!=v and r.random()<p]
        A,C,S=solve_tree(n,arcs,term)
        if A is None:out['nonforest']+=1;continue
        B=brute(n,arcs,term)
        assert A==B,(n,arcs,term,A,B)
        out['case']+=1;out['yes']+=A;out['component_kge4']+=C>=4
        out['max_states']=max(out['max_states'],S)
    print(dict(out))

def tied_tree(k, edges, length, blocked_edge=None):
    arcs=[]; n=0
    def vertex():
        nonlocal n
        n+=1
        return n-1
    start=[vertex() for _ in range(k)]; past=start[:]
    for h,(i,j) in enumerate(edges):
        A=[vertex() for _ in range(length)]
        B=[vertex() for _ in range(length)]
        ii,jj,ti,tj=(vertex() for _ in range(4))
        arcs.extend((u,v,1) for C in (A,B) for u,v in zip(C,C[1:]))
        arcs.extend((u,v,1) for u,v in [(A[-1],B[0]),(B[-1],A[0]),
                    (ii,A[0]),(jj,B[0]),(B[-1],ti),(A[-1],tj),
                    (past[i],ii),(past[j],jj)])
        if h!=blocked_edge:arcs.append((ii,ti,2*length+1))
        past[i],past[j]=ti,tj
    return n,arcs,list(zip(start,past))

if __name__=='__main__':
    checked=0
    for k,edges in [(4,[(0,1),(1,2),(2,3)]),
                    (7,[(0,1),(1,3),(0,2),(2,5),(1,4),(2,6)]),
                    (8,[(0,1),(2,3),(4,5),(1,2),(5,6),(3,4),(6,7)])]:
      for L in (2,4,10):
       for bad in (None, len(edges)//2):
        n,arcs,t=tied_tree(k,edges,L,bad)
        V,E,pi=supports(n,arcs,t)
        assert {(i,j) for i in range(k) for j in range(i+1,k) if V[i]&V[j]}=={tuple(sorted(e)) for e in edges}
        for i,j in edges:
            B=Counter(pi[i][v]-pi[j][v] for v in V[i]&V[j])
            assert max(B.values())>=L
        assert solve_tree(n,arcs,t)[0]==brute(n,arcs,t)==(bad is None)
        checked+=1
    print(checked,'actual cyclic high-tie tree fixtures')

if __name__=='__main__':
    r=Random(7309); nfa_cases=0
    for rep in range(600):
        n=r.randrange(4,10); v=r.sample(range(n),4); term=[(v[0],v[1]),(v[2],v[3])]
        arcs=[(u,v,r.choice([1,1,2])) for u in range(n) for v in range(n) if u!=v and r.random()<.59]
        P=supports(n,arcs,term)
        if P is None:continue
        V,E,pi=P
        loc=[v for v in sorted(V[1]) for _ in range(2)]
        start={u for u,v in enumerate(loc) if v==term[1][0] and r.random()<.7}
        final={u for u,v in enumerate(loc) if v==term[1][1] and r.random()<.7}
        adj=[[v for v,y in enumerate(loc) if y in E[1][x] and r.random()<.52] for x in loc]
        st, advance, accept=relation(0,1,(loc,start,final,adj),E,pi,term)
        def paths(x, es, terminal):
            if terminal(x):yield (x,)
            for y in es[x]:
                for p in paths(y,es,terminal):yield (x,)+p
        child_sets=[{loc[i] for i in p} for s in start for p in paths(s,adj,final.__contains__)]
        for w in paths(term[0][0],E[0],lambda v:v==term[0][1]):
            allowed=any(not(set(w)&c) for c in child_sets)
            curs=st
            for x in w[:-1]:curs=tuple({g for f in curs for g in advance(x,f)})
            assert any(accept(f) for f in curs)==allowed,(term,w,allowed,loc,start,final,adj)
            nfa_cases+=1
    cases=[(3,[(0,1,1),(1,2,1)],[(1,1),(0,2)],False),
           (5,[(0,1,1),(1,2,1),(0,2,2)],[(1,1),(0,2),(4,4)],True),
           (2,[(0,1,1)],[(0,1),(0,0)],False)]
    for n,a,t,result in cases:assert solve_tree(n,a,t)[0]==brute(n,a,t)==result
    print(nfa_cases,'fixed parent words against cloned-state child NFAs; 3 degenerate-terminal controls')
