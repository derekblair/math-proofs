# Independent check of the candidate family F_{k,a,Delta} (OUT1CR F10). Tiny brute force.
import itertools, sys
def F(k,a,D):
    w=2*k-2*a; p=D-(2*k-a-1); assert p>=0 and D-w>=0
    A=[('A',i) for i in range(a)]; W=[('W',i) for i in range(w)]; X=[('X',i) for i in range(D-w)]
    E=set()
    for u in A:
        for v in W+X: E.add(frozenset((u,v)))
    for u,v in itertools.combinations(W,2): E.add(frozenset((u,v)))
    for i,u in enumerate(W):
        for j in range(p): E.add(frozenset((u,('L',i,j))))
    return E
def adj(E):
    N={}
    for e in E:
        u,v=tuple(e); N.setdefault(u,set()).add(v); N.setdefault(v,set()).add(u)
    return N
def strong(e,f,N):
    return any(x==y or y in N[x] for x in e for y in f)
def longest_cycle_ge(N,L):
    # is there a simple cycle of length >= L ? DFS from each start (min vertex rule)
    order={v:i for i,v in enumerate(sorted(N,key=str))}
    best=0
    def dfs(s,v,path,seen):
        nonlocal best
        for u in N[v]:
            if u==s and len(path)>=3: best=max(best,len(path))
            elif u not in seen and order[u]>order[s]:
                seen.add(u); path.append(u); dfs(s,u,path,seen); path.pop(); seen.discard(u)
    for s in N: dfs(s,s,[s],{s})
    return best
for k in range(3,8):
    D=2*k-2; E=F(k,k-1,D); N=adj(E)
    maxdeg=max(len(N[v]) for v in N)
    allstrong=all(strong(e,f,N) for e,f in itertools.combinations(E,2))
    lc=longest_cycle_ge(N,2*k) if k<=6 else None
    conj=(2*k-1)*(D-k+1); Gk=2*k*k-3*k+2
    print(f"k={k} Delta={D} |V|={len(N)} |E|={len(E)} maxdeg={maxdeg} all_pairs_strong={allstrong} longest_cycle={lc} (need <{2*k}) conj={conj} G_k={Gk} F={len(E)} beats_conj_by={len(E)-conj}")
