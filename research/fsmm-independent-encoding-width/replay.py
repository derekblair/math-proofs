from fractions import Fraction as F
from itertools import product
from random import Random
def rank(A):
    B=[list(map(F,row)) for row in A]; r=0
    for j in range(len(A[0])):
        pivot=next((i for i in range(r,len(B)) if B[i][j]),None)
        if pivot is None:continue
        B[r],B[pivot]=B[pivot],B[r]
        for i in range(r+1,len(B)):
            if not B[i][j]:continue
            d=B[i][j]/B[r][j]
            for p in range(j,len(B[i])):B[i][p]-=d*B[r][p]
        r+=1
        if r==len(B):break
    return r
def incidence(q):
    I=list(product(range(q),repeat=2))
    return [[int((y-a*x-c)%q==0) for a,c in I] for x,y in I]
rng=Random(753)
nc=0
for q in (2,3,5,7):
    W=incidence(q); h=q*q
    assert rank(W)==h-q+1
    E=[(i,j) for i,j in product(range(h),repeat=2) if W[i][j]]
    assert len(E)==q**3
    assert all(sum(x*y for x,y in zip(W[i],W[j]))<=1 for i in range(h) for j in range(i))
    for s in range(20):
        M=[[w*rng.choice([-4,-3,-2,-1,1,2,3,4]) for w in row] for row in W]
        assert rank(M)>=F(h*q,2*q-1);nc+=1
    for _ in range(10):
        side=q+1
        # Arbitrary unique output slots; preserve original variable labels in coefficient rows.
        cells=rng.sample(list(product(range(side*q),repeat=2)),len(E))
        E0={(a,i) for (a,c),(i,j) in zip(cells,E)}
        E1={(c,j) for (a,c),(i,j) in zip(cells,E)}
        u={p:i for i,p in enumerate(sorted(E0))};v={p:i for i,p in enumerate(sorted(E1))}
        N=[[0]*len(v) for p in u]
        for (a,c),(i,j) in zip(cells,E):N[u[a,i]][v[c,j]]=1
        assert rank(N)>=h-q+1
        canonical=[[0]*h for p in range(h)]
        for (a,i),p in u.items():
            for (c,j),r in v.items():canonical[i][j]+=N[p][r]
        assert canonical==W
# Rational determinant choices for a toy raw-output span with all wanted and nuisance forms.
success=0
for n in range(1,9):
    side=4; t=n; c=2
    cells=rng.sample(list(product(range(side),repeat=2)),t+c)
    for trials in range(100):
        R=[]
        for p in range(c+1):
            a=[rng.randrange(-7,8) for _ in range(side)]
            b=[rng.randrange(-7,8) for _ in range(side)]
            R.append([a[i]*b[j] for i,j in cells])
        nuisance=[list(z) for z in zip(*(v[t:] for v in R))]
        if all(rank(nuisance+[[z[i] for z in R]])==c+1 for i in range(t)):
            success+=1;break
    else: raise AssertionError("all finite generic choices unexpectedly singular")
print(nc,'weighted affine-incidence rank checks, 40 split routings,',success,'generic exact-contraction controls')
