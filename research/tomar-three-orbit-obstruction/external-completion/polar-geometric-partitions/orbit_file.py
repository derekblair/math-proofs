from itertools import product
from collections import Counter,deque
from pathlib import Path

def B(x,y):return sum(x[i]*y[i+1]+x[i+1]*y[i] for i in (0,2,4))%3
def norm(x):
    t=next(z for z in x if z)
    return tuple(t*v%3 for v in x)
PP=[tuple(i//3**j%3 for j in range(6)) for i in range(1,729)]
PP=[v for v in PP if next(x for x in v if x)==1 and B(v,v)]
P=[v for v in PP if B(v,v)==2]; IDX={x:i for i,x in enumerate(P)}
C=[tuple(map(int,x.split())) for x in Path('cocliques.txt').read_text().splitlines()];ID={x:i for i,x in enumerate(C)}
def reflect(r):
    return [IDX[norm(tuple((u-t*B(x,r)*B(r,r)*2)%3 for u,t in zip(x,r)))] for x in P]
G=[reflect(r) for r in PP]
def trans(a,p):return ID[tuple(sorted(p[x] for x in C[a]))]
G=[tuple(trans(i,p) for i in range(len(C))) for p in G[::12]]
left=set(range(len(C)))
while left:
    v=min(left);A={v};Q=deque([v])
    while Q:
        u=Q.popleft()
        for p in G:
            z=p[u]
            if z not in A:A.add(z);Q.append(z)
    left-=A
    Path("orbit"+str(v)+".txt").write_text("\n".join(" ".join(map(str,C[i])) for i in sorted(A))+"\n")
    print(v,len(A),C[v])
