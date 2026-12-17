from collections import Counter
from itertools import combinations
from random import Random
def ring(n):return [(i,(i+1)%n) for i in range(n)]
def canon(E):return {tuple(sorted(e)) for e in E}
def recover(n,G,mode,d=None):
    D=Counter(i for e in G for i in e)
    if mode=='star':
        Z=[i for i in range(n) if not D[i]];assert len(Z)==1
        d=max(D.values());A=[i for i in range(n) if D[i]==d-1]
        assert len(A)==d and all(i not in Z for i in A)
        return G|canon((Z[0],i) for i in A)
    d=(max if mode=='delete' else min)(D[i] for i in range(n))
    A=tuple(i for i in range(n) if D[i]!=d)
    assert len(A)==2
    return G^{A}

def setup(n,H,G):
    E=sorted(H|G);P=[p for a,b in E for p in ((a,b),(b,a))]
    def B(F):
        return [set(j for j,(x,y) in enumerate(P) if v==x and y!=u and
            tuple(sorted((u,v))) in F and tuple(sorted((x,y))) in F) for u,v in P]
    return P,B(H),B(G)
def vec(B,r,t):
    V=[Counter({r:1})]
    for _ in range(t):
        Q=Counter()
        for u,c in V[-1].items():
            for v in B[u]:Q[v]+=c
        V.append(Q)
    return V
def check(n,G,H,E,t):
    P,B,C=setup(n,H,G);N=len(P)
    BT=[set() for _ in P]
    for i,R in enumerate(B):
        for j in R:BT[j].add(i)
    U=[(i,j,(1 if j in C[i] else -1)) for i in range(N) for j in sorted(B[i]^C[i])]
    # Stored resolvent row at dst(j) and column at src(j).
    row=[vec(B,j,t) for i,j,s in U];col=[vec(BT,i,t) for i,j,s in U]
    z=len(U);V=[]
    # K=(I-t V^T R U)^-1 with U column signed src and V col dst.
    for a in range(t):
        if not a:
            V.append([[int(i==j) for j in range(z)] for i in range(z)]);continue
        V.append([[sum(row[i][b-1][U[k][0]]*U[k][2]*V[a-b][k][j]
              for k in range(z) for b in range(1,a+1))
              for j in range(z)] for i in range(z)])
    base=[0]*(t+1)
    for e,(u,v) in enumerate(P):
        if u==0:
            R=vec(B,e,t)
            for a in range(1,t+1):base[a]+=R[a][e]
    out=[base[:] for _ in range(n)]
    true=[[0]*(t+1) for _ in range(n)]
    for e,(u,v) in enumerate(P):
        R=vec(C,e,t)
        for a in range(1,t+1):
            true[u][a]+=R[a][e]
            out[u][a]+=sum(U[i][2]*col[i][b][e]*V[d][i][j]*row[j][a-1-b-d][e]
                           for i in range(z) for j in range(z)
                           for b in range(a) for d in range(a-b))
    return out,true
def completions(n,G,k,mode):
    D=Counter(u for e in G for u in e)
    d=(max if mode=='delete' else min)(D[i] for i in range(n))
    affected=[i for i in range(n) if D[i]!=d]
    avail=[e for e in combinations(affected,2) if (e in G)==(mode=='insert')]
    for E in combinations(avail,k):
        if Counter(i for e in E for i in e)!={i:abs(D[i]-d) for i in affected}:continue
        yield G^set(E)

def test(n,X,G,k,mode,stats):
    choices=list(completions(n,G,k,mode))
    assert X in choices
    predictions=[]; reference=None
    for C in choices:
        V,R=check(n,G,C,None,6)
        predictions.append(V)
        if C==X:assert V==R
        if V!=R:stats['wrong non-VT candidates']+=1
        if reference is not None:assert R==reference
        reference=R
    stats['candidates']+=len(choices)
    if len(choices)>1:stats['ambiguous inputs']+=1
    initial=len(predictions)
    probes=0
    # Follow a lexicographic compressed trie path; compare against an
    # independently rerun sparse recurrence at the selected vertex.
    A,_,BG=setup(n,G,G)
    predictions.sort()
    for v in range(n):
        if predictions[0][v]==predictions[-1][v]:continue
        H=[0]*7
        for i,(u,_) in enumerate(A):
            if u==v:
                for h,V in enumerate(vec(BG,i,6)):
                    if h:H[h]+=V[i]
        assert H==reference[v]
        predictions=[P for P in predictions if P[v]==H]
        probes+=1
    assert predictions and all(P==reference for P in predictions)
    assert probes<=initial-1
    stats['direct queries']+=probes

rng=Random(641);stats=Counter()
for n in (7,8,9,10):
    X=canon(ring(n))
    for mode in ('delete','insert'):
        A=sorted(X if mode=='delete' else set(combinations(range(n),2))-X)
        for k in (2,3):
            for _ in range(5):
                G=X^set(rng.sample(A,k))
                test(n,X,G,k,mode,stats);stats[mode]+=1
# Guaranteed ambiguous non-VT false base: removing disjoint edges from C9,
# one alternative completion forms two components of lengths 3 and 6.
X=canon(ring(9));G=X-{(2,3),(0,8)}
assert len(list(completions(9,G,2,'delete')))>1
assert (G|{(0,2),(3,8)}) in list(completions(9,G,2,'delete'))
test(9,X,G,2,'delete',stats)
assert stats['wrong non-VT candidates'] and stats['direct queries']
print('PASS exact adjacency-only candidate/disagreement controls:',dict(sorted(stats.items())))
