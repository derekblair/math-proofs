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
    assert out==true
    return any(out[i]!=out[0] for i in range(n))
rng=Random(9);s=Counter()
for n in range(5,20):
    H=canon(ring(n)+[(i,(i+2)%n) for i in range(n) if n>=7 and n%2==1])
    for mode in ('delete','insert','star'):
        if mode=='delete':G=H-{rng.choice(sorted(H))}
        elif mode=='insert':G=H|{rng.choice(sorted(set(combinations(range(n),2))-H))}
        else:
            u=rng.randrange(n);G={x for x in H if u not in x}
        assert H==recover(n,G,mode)
        s[mode]+=check(n,G,H,mode,7)
print('PASS 45 adjacency-only recovered instances with all vertex counts through length 7;',dict(s))
