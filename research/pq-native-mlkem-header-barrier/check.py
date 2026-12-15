from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, isqrt

def cmpr(x,q,d):
    # nearest integer, halves up, followed by reduction modulo 2^d
    return ((2*(1<<d)*x+q)//(2*q))%(1<<d)

def poly_product(a,b,q):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]=(c[i+j]+x*y)%q
    return c

def toy_mul(a,b):
    O=[0]*4
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            O[(i+j)%4]=(O[(i+j)%4]+(-1 if i+j>=4 else 1)*x*y)%5
    return tuple(O)

def real_tables():
    q=3329
    assert all(q%i for i in range(2,isqrt(q)+1))
    assert pow(17,128,q)==q-1 and pow(17,256,q)==1
    roots=[pow(17,2*i+1,q) for i in range(128)]
    assert len(set(roots))==128
    assert all(pow(z,(q-1)//2,q)==q-1 for z in roots)
    prod=[1]
    for z in roots:
        prod=poly_product(prod,[-z,0,1],q)
    assert prod==[1]+[0]*255+[1]
    tally=Counter(cmpr(x,q,10) for x in range(q))
    hist=Counter(tally.values())
    assert hist=={3:767,4:257}
    cbd=Counter(sum(bits[:2])-sum(bits[2:]) for bits in product(range(2),repeat=4))
    assert cbd=={-2:1,-1:4,0:6,1:4,2:1}
    for off in range(1088):
        first=(8*off+9)//10
        past=(8*off+8*89)//10
        assert past-first>=70

def toy_control():
    # F5[X]/(X^4+1) = F5[X]/(X²−2) × F5[X]/(X²−3).
    # Inspect every ternary small y, all 625 uniform column values, and
    # all cyclic contiguous coefficient windows. Test shifted compression.
    ring=list(product(range(5),repeat=4))
    p=F(1,2)
    gamma=F(max(Counter(cmpr(x,5,1) for x in range(5)).values()),5)
    count=0
    rank_distribution=Counter()
    for y in product((-1,0,1),repeat=4):
        live=sum((y[0]+z*y[2])%5!=0 or (y[1]+z*y[3])%5!=0 for z in (2,3))
        mass=F(1)
        for v in y: mass*=F(1,2) if v==0 else F(1,4)
        rank_distribution[live]+=mass
        outs=[toy_mul(a,y) for a in ring]
        assert len(set(outs))==5**(2*live)
        for begin,ell in product(range(4),range(1,5)):
            chosen=[(begin+j)%4 for j in range(ell)]
            raw=Counter(tuple(out[j] for j in chosen) for out in outs)
            assert len(raw)==5**min(ell,2*live) and len(set(raw.values()))==1
            c=Counter(tuple(cmpr((out[j]+2*j+1)%5,5,1) for j in chosen) for out in outs)
            assert F(max(c.values()),625)<=gamma**min(ell,2*live)
            count+=1
    assert sum(rank_distribution.values())==1
    assert sum(r*gamma**(2*i) for i,r in rank_distribution.items())<=(p**2+gamma**2)**2
    # Shared matrix with shared tape is outside the theorem and yields duplicates.
    a,y=(1,2,3,4),(1,0,-1,1)
    def wire_pair(v):
        u=tuple(cmpr((z+1)%5,5,1) for z in toy_mul(a,y))
        return u, v
    x,z=wire_pair(0),wire_pair(1)
    assert x[0]==z[0] and x[1]!=z[1]
    return count

def exact_probabilities():
    M=64
    gamma=F(4,3329)
    beta=F(3,8)
    full=(beta**6+gamma**2)**128
    assert full==sum(comb(128,r)*beta**(6*(128-r))*gamma**(2*r) for r in range(129))
    assert full<F(1,1<<1086)
    assert (1<<512)*9*comb(M,2)*full<F(1,1<<560)
    w=89
    ell=(8*w-9)//10
    win=(1<<512)*M*(M-1)*(961-w)*(1089-w)*(gamma**ell+full)
    assert win<F(1,1<<135)
    near=(1<<512)*9*comb(M,2)*full*sum(comb(2560,j) for j in range(65))
    assert near<F(1,1<<133)
    # Rounding these upper bounds is exact (integer cross-products).
    # This does not assert that 88 or radius 65 fails the property.
    short=(1<<512)*M*(M-1)*(961-88)*(1089-88)*(gamma**((8*88-9)//10)+full)
    larger=near+(1<<512)*9*comb(M,2)*full*comb(2560,65)
    assert short>F(1,1<<128) and larger>F(1,1<<128)
    assert ((64*1088),(960+64*128))==(69632,9152)

if __name__=="__main__":
    real_tables()
    print("FIPS factorization, 1024 compression bins and exact CBD2 PASS")
    print("exhaustive toy CRT/projection/shifted-compression controls:",toy_control())
    exact_probabilities()
    print("exact union bounds: full <2^-560, 89-byte copying <2^-135, 64-bit sparse delta <2^-133")
