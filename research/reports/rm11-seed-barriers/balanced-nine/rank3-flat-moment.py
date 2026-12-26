"""Direct exact moment check for the rank-three minimum-eight flat."""
from itertools import product
from math import comb

def H(v):
    return [sum(a*(-1)**((y&x).bit_count()%2) for x,a in enumerate(v)) for y in range(len(v))]

def center(raw):
    F=[(a+1)%3-1 for a in H(raw)]
    return [16*a for a in H(F)],16*sum(bool(a) for a in F)

def scalar(a, k):
    return [(t*t, a*t, s*t)
            for t in range(-k,k+1,2) if (t+a-2)%4==0
            for s in (-1,1) if s*(a-3*t) in (6,-2,-10,-18)]

def moment(A,k):
    rows={(0,0,0)}
    for a in A:
        rows={(e+ee,c+cc,b+bb) for e,c,b in rows for ee,cc,bb in scalar(a,k)
              if e+ee<=128*k}
    hits=set()
    for e,c,b in rows:
        q, cr=divmod(128*k-c,128)
        if cr or not 0<=q<=min(k,12-k): continue
        count, er=divmod(128*k-e-4*120,32)
        if er or not 0<=count<=120: continue
        B=b-2*120+8*count
        if -16*k<=B<=16*k: hits.add((q,B))
    return hits

fixed={0,1,2,4}
other=sorted(set(range(8))-fixed)
c=0; hits=[]
for markers in product((-1,1),repeat=4):
    S=[1]*8
    for x,a in zip(other,markers): S[x]=a
    A,u=center(S)
    assert len(A)==8
    for k in range(u%2,13,2):
        c+=1
        R=moment(A,k)
        assert not any(B>=0 and B%16==0 for q,B in R),(S,k,R)
        if R: hits.append((S,k,sorted(R)))
assert c==112 and len(hits)==1
print("normalized sign rows",16,"correction scopes",c,"relaxed live",hits)
print("signed-pin compatible",0)
