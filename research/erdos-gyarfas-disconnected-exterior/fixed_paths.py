from itertools import combinations, permutations
from collections import Counter
def dyadic(q): return q>=4 and q&(q-1)==0
def solve(n,L,partner):
    V=range(n)
    P=range(L+1)
    O=tuple(range(L+1,n))
    forbid=(3,5,6,8)
    cross=(6,8,9)
    allowed={x for x in range(3,n) if not any(dyadic(x+s) for s in forbid) and not any(dyadic(x+y+s) for y in partner for s in cross)}
    base=[(i,i+1) for i in range(L)]
    poss_chords=[(u,v) for u,v in combinations(P,2) if v-u>1 and L+1-(v-u) in allowed and not dyadic(v-u+1)]
    diffs={d for d in range(1,L+1) if L+2-d in allowed and not dyadic(d+2)}
    armsets=[()]
    for i in P:
        armsets += [A+(i,) for A in armsets if all(i-a in diffs for a in A)]
    def good(edges):
        g=[set() for _ in V]
        for u,v in edges:g[u].add(v);g[v].add(u)
        if any(len(g[u]&g[v])>1 for u,v in combinations(V,2)):return False
        def bad_route(v,visited,l):
            if v==L:return l not in allowed
            return any(bad_route(w,visited|{w},l+1) for w in g[v]-visited)
        if bad_route(0,{0},0):return False
        def close8(origin,v,seen,left):
            if left==0:return origin in g[v]
            return any(close8(origin,w,seen|{w},left-1) for w in g[v]-seen if w>origin)
        return not any(close8(v,v,{v},7) for v in V)
    def skeletons():
        E=list(combinations(O,2));seen=set()
        for k in range(len(E)+1):
            for Q in combinations(E,k):
                Q=tuple(Q)
                if Q in seen:continue
                for p in permutations(O):
                    mp=dict(zip(O,p))
                    seen.add(tuple(sorted(tuple(sorted((mp[u],mp[v]))) for u,v in Q)))
                yield Q
    counts=Counter()
    hard=[]
    def rec(S, choices, z, data, idx):
        if idx==len(O):
            counts[(len(S),'seeds')]+=1
            covered=set().union(*z)
            options=[c for c in poss_chords if not any(e in c and e in covered for e in (0,L)) and good(data+[c])]
            missing=set(P)-covered-{v for c in options for v in c}
            if not missing:
                counts[(len(S),'complete-cover')]+=1
                hard.append((S,z,options))
            return
        for Z,edges in choices[idx]:
            if any(sum(e in w for w in z)+int(e in Z)>1 for e in (0,L)):continue
            if any(len(set(w)&set(Z))>1 for w in z):continue
            if good(data+edges):rec(S,choices,z+[Z],data+edges,idx+1)
    for S in skeletons():
        vals=[[(A,[(u,i) for i in A]) for A in armsets if len(A)+sum(u in e for e in S)>=3] for u in O]
        if good(base+list(S)):rec(S,vals,[],base+list(S),0)
    print((n,L), 'allowed',sorted(allowed),'diffs',sorted(diffs),'arms',len(armsets),'counts',dict(counts),'hard',len(hard),flush=True)
    if hard: print('first unresolved',hard[0],flush=True)
    return counts,hard
if __name__=='__main__':
    for n,L in [(17,15),(18,15),(19,15),(20,15),(21,15),(22,15),(19,16),(20,16),(21,16),(22,16),(23,16)]:
        counts,hard=solve(n,L,(12,14,16) if L==15 else (4,6,15))
        assert not hard
        expected={(1,'seeds'):12} if (n,L)==(19,16) else {}
        assert dict(counts)==expected,(n,L,counts)
