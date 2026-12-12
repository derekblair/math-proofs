"""Exact finite controls for the abstract mobile polynomial model, no cryptography."""
from itertools import combinations, product
from random import Random

def powers(a,r,p):
    return [pow(a,i,p) for i in range(r)]

def equations(n,r,F,L,p,full_boundary=False):
    T=len(F)
    assert len(L)==T-1
    dim=r*T
    rows=[]
    def zero(j,a):
        row=[0]*(dim+1)
        row[j*r:(j+1)*r]=powers(a,r,p)
        row[-1]=-pow(a,r,p)%p
        rows.append(row)
    for j,s in enumerate(F):
        for a in s:
            zero(j,a)
    for j,s in enumerate(L):
        for a in s:
            if full_boundary:
                zero(j,a);zero(j+1,a)
            else:
                row=[0]*(dim+1)
                v=powers(a,r,p)
                row[j*r:(j+1)*r]=v
                row[(j+1)*r:(j+2)*r]=[-b%p for b in v]
                rows.append(row)
    return dim,rows

def feasible(n,r,F,L,p,full_boundary=False):
    dim,A=equations(n,r,F,L,p,full_boundary)
    t=0
    for k in range(dim):
        j=next((j for j in range(t,len(A)) if A[j][k]),None)
        if j is None:
            continue
        A[t],A[j]=A[j],A[t]
        inv=pow(A[t][k],-1,p)
        for h in range(t+1,len(A)):
            c=A[h][k]*inv%p
            if c:
                A[h]=[(x-c*y)%p for x,y in zip(A[h],A[t])]
        t+=1
    return not any(not any(row[:-1]) and row[-1] for row in A)

def small_all():
    opts=[()] + [(i,) for i in range(4)]
    fail=0
    for v in product(opts,repeat=5):
        F,L=v[:3],v[3:]
        assert feasible(4,3,F,L,7)
        assert feasible(4,3,F,L,7,True)
        if not feasible(4,2,F,L,7):
            fail+=1
    assert fail>0
    print("all 3125 three-epoch f=b=1 profiles pass degree3, even both-version; degree2 failures:",fail)

def anchoring(n,f,b):
    assert f>=1
    k=min(n,f+2*b)
    z=min(n,f)
    a=min(k-z,b)
    c=k-z-a
    Fm=list(range(z))
    A=list(range(z,z+a))
    B=list(range(z+a,z+a+c))
    before=[A[j:j+f] for j in range(0,len(A),f)]
    after=[B[j:j+f] for j in range(0,len(B),f)]
    F=before+[Fm]+after
    L=[A]*len(before)+[B]*len(after)
    assert len(F)==len(L)+1
    return k,F,L

def general_clamps():
    cases=0
    for n in range(1,9):
        for f in range(1,5):
            for b in range(0,n+1):
                k,F,L=anchoring(n,f,b)
                assert not feasible(n,k-1,F,L,251)
                assert feasible(n,k,F,L,251)
                cases+=1
    r,F,L=anchoring(64,4,4)
    assert r==12 and len(F)==3
    assert not feasible(64,11,F,L,251)
    assert feasible(64,12,F,L,251)
    print("exact worst-case anchor controls:",cases,"clamped sizes plus actual 64-worker degree11/12 boundary")

def random_rank():
    rng=Random(141184)
    for _ in range(60):
        F=[sorted(rng.sample(range(64),rng.randrange(5))) for _ in range(7)]
        L=[sorted(rng.sample(range(64),rng.randrange(5))) for _ in range(6)]
        assert feasible(64,12,F,L,251)
        assert feasible(64,12,F,L,251,True)
    print("60 additional seven-epoch exact rank controls with both-version reads")

if __name__=="__main__":
    small_all()
    general_clamps()
    random_rank()
