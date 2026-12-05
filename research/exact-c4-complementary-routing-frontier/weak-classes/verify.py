from random import Random
from collections import defaultdict
r=Random(881)
ex=[0,0,0]
for _ in range(9500):
    X,U,Z=[r.randrange(1,10) for _ in range(3)]
    g=[r.randrange(r.randrange(1,Z+1)) for z in range(Z)]
    C={c:{z for z in range(Z) if g[z]==c} for c in set(g)}
    A=[{u:r.randrange(-3,4) for u in range(U) if r.randrange(2)} for x in range(X)]
    B=[{z:r.randrange(-3,4) for z in range(Z) if r.randrange(2)} for u in range(U)]
    S0=[{z for z in range(Z) if r.randrange(3)} for x in range(X)]
    S=[{z:r.randrange(-3,4) for z in ss} for ss in S0]
    buckets=[{c:{z:v for z,v in row.items() if g[z]==c} for c in C} for row in B]
    full=[{c for c in C if C[c]<=set(row)} for row in S]
    rem=[{z:v for z,v in row.items() if g[z] not in full[x]} for x,row in enumerate(S)]
    count=sum(a*b*S[x][z] for x in range(X) for u,a in A[x].items()
        for c in full[x] for z,b in buckets[u][c].items())
    residue=sum(a*B[u].get(z,0)*v for x,row in enumerate(rem)
        for z,v in row.items() for u,a in A[x].items())
    literal=sum(A[x].get(u,0)*B[u].get(z,0)*S[x].get(z,0)
        for x in range(X) for u in range(U) for z in range(Z))
    charged=sum(len(buckets[u][c]) for x in range(X) for u in A[x] for c in full[x])
    assert count+residue==literal
    assert charged==sum(1 for x in range(X) for u in A[x] for z in B[u]
        if z in S[x] and g[z] in full[x])
    ex[0]+=count!=0;ex[1]+=residue!=0;ex[2]+=any(0 in row.values() for row in S)
assert min(ex)>100
print('9500 signed literal controls, nonzero core/residual and retained zeros:',ex)
