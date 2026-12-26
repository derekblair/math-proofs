#!/usr/bin/env python3
from math import comb
from collections import Counter
from pathlib import Path
N=18
def series(sign):
    M={(0,0):1}
    P={}
    for n in range(1,N+1):
        if n==1:
            P[1,1]=1
        else:
            for (i,l),v in M.items():
                if i==n-1 and v: P[n,l]=v
        # Update only with planted types from this degree.
        for (i,l),c in tuple(P.items()):
            if i!=n: continue
            D=Counter(M)
            for (j,k),v in M.items():
                for t in range(1,(N-j)//i+1):
                    D[j+t*i,k+t*l]+=v*comb(sign*c+t-1,t)
            M=D
    R=Counter({l:v for (i,l),v in M.items() if i==N-1})
    for (i,l),v in P.items():
        if i==N-1:
            R[l+1]+=sign*v
            R[l]-=sign*v
    pair=Counter()
    for (i,l),v in P.items():
        for (j,k),w in P.items():
            if i+j==N: pair[l+k]+=v*w
    diag=Counter({2*l:v for (i,l),v in P.items() if 2*i==N})
    if sign==1:
        return [R[l]-(pair[l]-diag[l])//2 for l in range(2,N)]
    # At even order no vertex-rooted orientation is reversal-fixed:
    # every child of its root would need a partner of equal order.
    return [(R[l]-pair[l], diag[l]) for l in range(2,N)]
U=series(1)
S=series(2)
want=[list(map(int,row.split())) for row in Path('SIGNED-ACCEPTANCE.tsv').read_text().splitlines() if not row.startswith('#')]
for l,u,(s,f) in zip(range(2,N),U,S):
    assert not (s+f)%2
    o=(s+f)//2
    assert [l,u,o]==want[l-2]
    print(l,u,s,f,o)
print('TOTAL',sum(U),sum(s for s,f in S),sum(f for s,f in S),
      sum((s+f)//2 for s,f in S))
