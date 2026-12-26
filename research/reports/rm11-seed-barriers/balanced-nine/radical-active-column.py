"""Exact four-point lift identities for sparse active columns (dimension six)."""
from itertools import product

def had(xs):
    n=len(xs)
    return [sum(v*(-1)**((a&x).bit_count()%2) for x,v in enumerate(xs)) for a in range(n)]

def lift(x):
    return (x+1)%3-1

# Verify the 3-term real lift identity on all signs and evaluation patterns.
for eps1,eps2,eps3 in product((-1,1),repeat=3):
    assert 4*lift(eps1+eps2+eps3)==eps1+eps2+eps3-3*eps1*eps2*eps3

for e in product((-1,1),repeat=4):
    assert 8*lift(sum(e))==-sum(e)+3*sum(e[i]*e[j]*e[k]
        for i in range(4) for j in range(i+1,4) for k in range(j+1,4))

def counts(N,S,E):
    possible=[]
    for n4 in range(N+1):
        for n2 in range(N-n4+1):
            n1=N-n4-n2
            used=n1+4*n2+16*n4
            if n1-2*n2+4*n4!=S or E<used or (E-used)%9:continue
            n3=(E-used)//9
            if n3>64-N:continue
            possible.append((n1,n2,n4,n3))
    return possible

assert counts(64,4,142)==[(42,21,1,0)]
assert {2*t[2]+t[3] for t in counts(32,-4,140)}=={8}
assert {2*t[2]+t[3] for t in counts(48,-6,138)}=={4}
assert {2*t[2]+t[3] for t in counts(48,12,138)}=={6}
# An actual ±4 entry of a normal column forces all other columns zero.
for u in product((0,1,-1),repeat=4):
    U=had(u)
    for a in range(4):
        if abs(U[a])==4:assert all(U[b]==0 for b in range(4) if b!=a)

# After singleton/small-weight exclusions, four terms could only be (2,2,0).
for s in (3,4,5):
    T=108+2*s
    E=8*s+8
    for h in (0,16,32):
        n=64-2*h
        surv=[]
        for x in range(h+1):
            for y in range(n+1):
                for z in range(h+1):
                    if 2*h+x+4*n-2*y+4*z==T and x+4*y+16*z==E:
                        surv.append((x,y,z))
        assert not surv

# For the remaining rank-two branch, h0+2h2=64-8s.
print("Singleton unique (n1,n2,n4,n3):",counts(64,4,142))
print("Pairs and triples:",counts(32,-4,140),counts(48,-6,138),counts(48,12,138))
for s in (3,4,5):
    print("s",s,"d",148-2*s,"h2 in",(5,(56-8*s)//2))
