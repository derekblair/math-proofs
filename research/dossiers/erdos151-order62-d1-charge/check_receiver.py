"""Exact standalone replay of the receiver-side mask census (Python 3.10+)."""
import json,itertools as it
from pathlib import Path
from collections import Counter
from itertools import permutations,combinations,combinations_with_replacement
from functools import cache,lru_cache
D=Path(__file__).resolve().parent
inputs=json.loads((D/'local-data.json').read_text())
J={int(r):{'S':x} for r,x in inputs['charts'].items()}
links=inputs['marked8']
B=json.loads((D/'active9-all-marked.json').read_text())
@lru_cache(None)
def admits(d,h):
    for L in links:
        E={frozenset(e) for e in L}
        for w in range(8):
            N=[u for u in range(8) if frozenset((w,u)) in E]
            if len(N)!=d:continue
            X=[z for z in range(8) if z!=w and z not in N]
            for A in combinations(X,len(h)):
                if not any(frozenset(x) in E for x in combinations(A,2)):continue
                for O in permutations(N):
                    m={v:sum(1<<j for j,u in enumerate(O) if frozenset((u,v)) in E) for v in A}
                    if tuple(sorted(m.values()))!=h:continue
                    if any(m[a]==m[b]!=0 and frozenset((a,b)) in E for a,b in combinations(A,2)):continue
                    return True
    return False

def possible(S,e,q):
    R=[2]*9+[0];R[e]=1;R[q]+=1
    N=[tuple(w for w in range(9) if s>>w&1) for s in (*S,0)]
    def base(u,v):
        if v in N[u]:return not (e in (u,v) and R[e]==1)
        return all(k in (e,9) or len(N[k])==2 for k in (u,v))
    P=[]
    for u in range(10):
        M=[v for v in range(10) if u!=v and R[v] and base(u,v)]
        if not R[u]:
            P.append([()]);continue
        X=[]
        for Y in combinations_with_replacement(M,R[u]):
            if any(Y.count(x)>R[x] for x in Y):continue
            p=tuple(sorted(1<<N[u].index(v) if v in N[u] else 0 for v in Y))
            if u not in (e,9) and not admits(len(N[u]),p):continue
            X.append(Y)
        P.append(X)
    def row(L):
        if not all(L):return
        if all(len(x)==1 for x in L):
            for u in range(10):
                for v in range(u+1,10):
                    if L[u][0].count(v)!=L[v][0].count(u):return
            yield tuple((u,v) for u in range(10) for v in L[u][0] if u<v);return
        u=min((len(X),v) for v,X in enumerate(L) if len(X)>1)[1]
        for X in L[u]:
            Q=[[Z for Z in Lop if Z.count(u)==X.count(v)] if v!=u else [X]
                for v,Lop in enumerate(L)]
            yield from row(Q)
    yield from row(P)
@cache
def proj(d,H):
    M=set()
    for E in links:
        A=[set() for _ in range(8)]
        for a,b in E:A[a].add(b);A[b].add(a)
        for w in range(8):
            N=A[w]
            if len(N)!=d:continue
            C=sorted(set(range(8))-N-{w})
            for nb in it.permutations(N):
                m={x:sum(1<<i for i,v in enumerate(nb) if v in A[x]) for x in C}
                for Hs in it.combinations(C,len(H)):
                    if tuple(sorted(m[x] for x in Hs))!=H:continue
                    if any(m[x]==m[y]!=0 and y in A[x] for x,y in it.combinations(Hs,2)):continue
                    if not any(y in A[x] for x,y in it.combinations(Hs,2)):continue
                    M.add(tuple(sorted(m[x] for x in C if x not in Hs)))
    return tuple(sorted(M))
def pgen(r,F,gx,Budget):
    """gx is None or the actual original ghost using the reverse slot."""
    S=J[r]['S'][:9]; old=find_local(S,F,gx)
    target=tuple(Budget)
    V=range(11)
    cp={}
    if min(cp.values(), default=0)<0:return
    ts=[]
    def coordinate(u,s):
        return sum(1<<j for j,v in enumerate(old[u][0]) if v in s)
    for h in combinations(V,3):
        C=tuple(p for p in combinations(h,2) if p in cp)
        if any(cp[p]==0 for p in C):continue
        tags=tuple((u,coordinate(u,h)) for u in h if u<9 and old[u][1] is not None)
        if any(not any(m in row for row in old[u][1]) for u,m in tags):continue
        ts.append((h,C,tags))
    thru=[tuple(i for i,(h,_,_) in enumerate(ts) if u in h) for u in V]
    cur=list(target); seen=[[] for _ in range(9)]; rem=cp.copy(); sel=[]
    @cache
    def ok(u,M):
        m=Counter(M)
        return any(all(row.count(k)>=n for k,n in m.items()) for row in old[u][1])
    def eligible(i):
        h,C,t=ts[i]
        return (all(cur[u] for u in h) and all(rem[p] for p in C) and
                  all(ok(u,tuple(sorted((*seen[u],s)))) for u,s in t))
    def run():
        if not any(cur):
            assert len(sel)==9
            yield tuple(ts[i][0] for i in sel),tuple(p for p in rem if rem[p]==0)
            return
        n,_,u,U=min((len(z),-cur[u],u,z) for u in V if cur[u] for z in [[i for i in thru[u] if eligible(i)]])
        if not n:return
        def add(need,start):
            if not need:
                yield from run();return
            for j in range(start,n):
                k=U[j]
                if not eligible(k):continue
                h,C,tag=ts[k]
                for v in h:cur[v]-=1
                for e in C:rem[e]-=1
                for v,vtag in tag:seen[v].append(vtag)
                sel.append(k)
                yield from add(need-1,j)
                sel.pop()
                for v,_ in tag:seen[v].pop()
                for e in C:rem[e]+=1
                for v in h:cur[v]+=1
        yield from add(cur[u],0)
    yield from run()

@cache
def eprof(d):
    """If exceptional hit is lone, its remaining eight-link has no hit."""
    from itertools import permutations
    P=set()
    for E in links:
        N=[set() for _ in range(8)]
        for x,y in E:N[x].add(y);N[y].add(x)
        for w,A in enumerate(N):
            if len(A)!=d:continue
            for B in permutations(A):
                C=set(range(8))-A-{w}
                P.add(tuple(sorted(sum(1<<j for j,v in enumerate(B) if v in N[x]) for x in C)))
    return tuple(sorted(P))

def find_local(S,F,gx):
    N=[tuple(v for v in range(9) if m>>v&1) for m in S]
    H=[tuple(v if u==a else a for a,v in F if u in (a,v)) for u in range(9)]
    P=[]
    for u,ns in enumerate(N):
        d=len(ns)
        if u==8:
            P.append((ns,eprof(d) if gx is not None else None));continue
        h=tuple(sorted(1<<ns.index(v) if v in ns else 0 for v in H[u]))
        P.append((ns,proj(d,h)))
    return P
@cache
def atlas_options(n, masks):
    out=set()
    M=len(masks)
    for edges in links:
        E={frozenset(e) for e in edges}
        edge=lambda a,b:frozenset((a,b)) in E
        for w in range(8):
            N=[z for z in range(8) if edge(w,z)]
            if len(N)!=n:continue
            X=[z for z in range(8) if z!=w and not edge(w,z)]
            assert len(X)==M
            for nbr in it.permutations(N):
                tag=lambda z:sum(1<<i for i,a in enumerate(nbr) if edge(a,z))
                U=[tag(z) for z in X]
                for x in it.permutations(range(M)):
                    if tuple(U[i] for i in x)!=masks:continue
                    out.add(sum(1<<k for k,(i,j) in enumerate(it.combinations(x,2)) if edge(X[i],X[j])))
    return tuple(sorted(out))

def fixed_supports(F,g,W):
    A=11
    gv=None if g is None else g-1
    hit=tuple(tuple(sorted((a,b if b!=9 else gv,A))) for a,b in F)
    assert all(x is not None for p in hit for x in p)
    return hit+W

def main():
    roster={(r,e,q,F) for r,T in J.items() for e in range(9) for q in range(10)
            for F in possible(T['S'],e,q)}
    sizes=Counter((r,e,q==e) for r,e,q,F in roster)
    assert sizes=={(1,8,True):8,(1,8,False):1,(38,8,True):8,(38,8,False):1}
    out=Counter()
    for r,e,q,F in sorted(roster):
        S=J[r]['S'];d=[x.bit_count() for x in S]
        ns=tuple(v for v in range(9) if S[e]>>v&1)
        for j in (4,5):
            for g in ([None] if e==q else [11]):
                budgets=[(8 if u==e else 7)-d[u]-sum(u in p for p in F) for u in range(9)]
                budgets += [10-sum(u in p for p in B[j][-1])-(u==g) for u in (10,11)]
                assert sum(budgets)==27
                for W,_ in pgen(r,F,g,budgets):
                    X=fixed_supports(F,g,W)
                    masks=tuple(sum(1<<i for i,v in enumerate(ns) if v in p)
                        for k,p in enumerate(X) if e in p and (g is None or k>=9))
                    m=tuple(sorted(z.bit_count() for z in masks))
                    if g is None:
                        out['all-old',m]+=1
                    else:
                        possible_edges=tuple(sorted({4+sum(m)+z.bit_count()
                                                     for z in atlas_options(4,masks)}))
                        out['lone',m,possible_edges]+=1
    assert out=={
       ('all-old',(1,1,1,1)):8976,
       ('all-old',(0,1,1,2)):2472,
       ('lone',(1,1,2),(10,)):5040,
    },out
    print(dict(sizes))
    print(dict(out))

if __name__=='__main__':main()
