from random import Random
from collections import Counter
from fractions import Fraction
rng=Random(588)

def check(n,E,S,H):
    A=[p for u,v in E for p in ((u,v),(v,u))]
    B=[[j for j,(x,y) in enumerate(A) if x==v and y!=u] for u,v in A]
    J=[i for i,(u,v) in enumerate(A) if u in S or v in S]
    I=set(range(len(A)))-set(J)
    def traces(R):
        T=[0]*(H+1);R=set(R)
        for u in R:
            P={u:1}
            for l in range(1,H+1):
                Q=Counter()
                for v,c in P.items():
                    for w in B[v]:
                        if w in R:Q[w]+=c
                T[l]+=Q[u];P=Q
        return T
    T={j:[Counter() for _ in range(H+1)] for j in J}
    for j in J:
        P={j:1}
        for l in range(1,H+1):
            Q=Counter()
            for v,c in P.items():
                for w in B[v]:
                    if w in I:Q[w]+=c
                    else:T[j][l][w]+=c
            P=Q
    cross=[Fraction(0)]*(H+1)
    for j in J:
        P={(0,j):1}
        for k in range(1,H+1):
            Q=Counter()
            for (a,v),c in P.items():
                for b in range(1,H-a+1):
                    for w,d in T[v][b].items():Q[a+b,w]+=c*d
            for a in range(1,H+1):cross[a]+=Fraction(a*Q[a,j],k)
            P=Q
    assert [a+b for a,b in zip(traces(I),cross)]==traces(range(len(A)))
    return sum(cross)>0

checks=live=0
for _ in range(160):
    n=rng.randrange(5,13);E=[];d=Counter()
    for i in range(n):
        for j in range(i+1,n):
            if d[i]<4 and d[j]<4 and rng.random()<.31:
                E.append((i,j));d[i]+=1;d[j]+=1
    for S in (set(),set(range(n)),set(rng.sample(range(n),rng.randrange(n+1)))):
        live+=check(n,E,S,10);checks+=1
print('PASS',checks,'exact dart-trace/Schur checks through degree 10;',
      live,'nonzero cross-separator tests')
