from itertools import combinations,product
from collections import Counter

PAL=(6,-2,-10,-18)
def H(a):return [sum(t*(-1)**((y&x).bit_count()%2) for x,t in enumerate(a)) for y in range(len(a))]
def shape_bank(smax):
    for r in range(smax):
        for s in range(r+1,min(smax,1<<r)+1):
            S=(0,*(1<<j for j in range(r)))
            for E in combinations([x for x in range(1<<r) if x not in S],s-len(S)):
                for Sg in product((1,-1),repeat=len(E)):
                    v=[0]*(1<<r)
                    for x in S:v[x]=1
                    for x,f in zip(E,Sg):v[x]=f
                    a=[(((-1)**r*t+1)%3)-1 for t in H(v)]
                    A=[(128>>r)*x for x in H(a)] + [0]*(128-(1<<r))
                    yield r,s,(128>>r)*sum(t!=0 for t in a),Counter(map(abs,A))

def hist_feasible(k,A,bmin):
    J=list(range(2,k+1,4))
    contribution={j:((j*j-4)//32, (0 if j<=6 else 1 if j<=14 else 3 if j<=22 else 6)) for j in J}
    allowed={
        t:[contribution[j] for j in J
           if t in {abs(3*(-1 if j%8==2 else 1)*j + p) for p in PAL}]
        for t in A
    }
    if not all(allowed.values()):return False
    s1=4*k-16; cap=(2*k-24-bmin)//2
    V={(0,0)}
    for t in sorted(A,reverse=True):
        for _ in range(A[t]):
            V={(u+x,v+y) for u,v in V for x,y in allowed[t] if u+x<=s1 and v+y<=cap}
            if not V:return False
    return any(u==s1 for u,v in V)
# At the 96 external zero frequencies, q=q0. In affine rank five the
# remaining 32 are supported exactly on the normalized frequency hull.
def feasible_alt(k,A,flip):
    J=range(2,k+1,4)
    pairs={}
    for a in A:
        filt=[]
        for j in J:
            f=j if j%8==6 else -j
            if a and flip:f=-f
            if a in {abs(3*f+b) for b in PAL}:filt.append((j*j,f))
        if not filt:return False
        pairs[a]=filt
    lo,hi=32,16*k
    target=128*k
    R={(0,0)}
    for a in sorted(A,reverse=True):
        for n in range(A[a]):
            R={(u+j,v+f) for u,v in R for j,f in pairs[a] if u+j<=target}
            if not R:return False
    return sorted({v//16 for u,v in R if u==target and lo<=v<=hi and v%32==0})

S=[(r,s,u,A) for r,s,u,A in shape_bank(6) if s==6]
F={tuple(sorted(A.items())) for r,s,u,A in S if r==5}
assert len(F)==1
hist=Counter(dict(next(iter(F))))
assert hist=={0:96,4:6,12:20,36:6}
for k in range(2,28,2):
    possible=set()
    for r,s,u,A in S:
        if r==5:
            L=feasible_alt(k,A,True)
            if L:possible.add((r,u,'flip hull',tuple(L)))
        for rank,bmin in ((7,4),(6,k)):
            if hist_feasible(k,A,bmin):possible.add((r,u,'usual',rank))
    assert not possible or k>=12
    assert all(r!=5 or q=='flip hull' for r,u,q,b in possible)
    assert all(r==5 or k>=16 for r,u,q,b in possible)
    print(k,sorted(possible),flush=True)
