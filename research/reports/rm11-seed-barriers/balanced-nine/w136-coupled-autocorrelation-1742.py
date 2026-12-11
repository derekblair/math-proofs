"""Exact controls of the Walsh/autocorrelation identity used in the coupled modulus-16 cut."""
from random import Random
N=256
def H(x):
    x=list(x)
    for d in (1,2,4,8,16,32,64,128):
        for i in range(N):
            if not i&d:
                a,b=x[i],x[i^d]
                x[i],x[i^d]=a+b,a-b
    return x
# Nonsingular elliptic form: one anisotropic block and three hyperbolic blocks.
q=lambda x: sum(((x>>(2*i))&1)*((x>>(2*i+1))&1) for i in range(4))%2 ^ ((x&1)^((x>>1)&1))
eps0=-1
sig=[1-2*q(i) for i in range(N)]
ep=[x//16 for x in H(sig)]
assert ep[0]==eps0 and sum(q(i) for i in range(N))==136
M=lambda x: ((x&0x55)<<1)|((x&0xAA)>>1)
assert all(ep[x^y]==eps0*ep[x]*ep[y]*(1-2*((M(x)&y).bit_count()&1)) for x in range(N) for y in range(N))
rng=Random(1742)
for _ in range(128):
    z=rng.choice((98,100,102))
    S=set(rng.sample(range(N),z))
    F=set(rng.sample(list(set(range(N))-S),rng.randrange(30)))
    u=[rng.choice((-1,1)) if i in S else 0 for i in range(N)]
    v=[0 if i in S else ep[i]*(1 if i in F else -1) for i in range(N)]
    U,V=H(u),H(v)
    an,bn=H([x*x for x in U]),H([x*x for x in V])
    assert all((x-y)%1024==0 for x,y in zip(an,bn))
    C=[104-40*sig[i]-U[i]**2 for i in range(N)]
    Y=[s*x for s,x in zip(sig,V)]
    R=[140-4*Y[i]-V[i]**2 for i in range(N)]
    A,B,G=H(C),H(R),H([int(i in S)+2*int(i in F)-1 for i in range(N)])
    assert H(Y)==[16*eps0*ep[i]*G[M(i)] for i in range(N)]
    assert all((640*ep[i]+A[i]-64*eps0*ep[i]*G[M(i)]-B[i])%1024==0 for i in range(N))
print('exact controls: 65,536 quadratic shift pairs and 32,768 coupled autocorrelation congruences')
from functools import reduce
from operator import xor
mask3=[x for x in range(N) if x.bit_count()==3]
def coeff(a):
    a=list(a)
    for d in (1,2,4,8,16,32,64,128):
        for x in range(N):
            if x&d:a[x]-=a[x^d]
    return a
P=lambda i,j: int(bool(M(i)&j))
def wedge(T,x):
    i,j,k=tuple(1<<z for z in range(8) if x>>z&1)
    return bool(T&i)*P(j,k)^bool(T&j)*P(i,k)^bool(T&k)*P(i,j)
assert len({tuple(wedge(t,x) for x in mask3) for t in range(N)})==N
for _ in range(192):
    n=rng.randrange(1,N)
    S,T=[set(rng.sample(range(N),n)) for _ in range(2)]
    D=reduce(xor,S)^reduce(xor,T)
    Gs,Gt=[H([int(j in Z) for j in range(N)]) for Z in (S,T)]
    F=coeff([2*e*(a-b) for e,a,b in zip(ep,Gs,Gt)])
    assert all(F[x]%16==8*wedge(D,x) for x in mask3)
print('moment controls: 10,752 cubic differences and 256 distinct wedge signatures')
signatures={tuple(wedge(t,x) for x in mask3):t for t in range(N)}
def decode(coeffs):
    s=tuple(coeffs[x]%16 for x in mask3)
    if any(v not in (0,8) for v in s):return None
    return signatures.get(tuple(v//8 for v in s))
def spectral_xor(A,B,S,m):
    """Return the only possible low-set XOR, or None if no cubic solution."""
    R=set(range(m))
    A,B,S,R=map(set,(A,B,S,R))
    X=H([int(i in A)+2*int(i in B)-2*int(i in R) for i in range(N)])
    Y=H([int(i in S) for i in range(N)])
    T=decode(coeff([Y[M(i)]-eps0*(10+ep[i]*X[i]) for i in range(N)]))
    return None if T is None else T^reduce(xor,R,0)
for t in range(N):
    G=[0]*N
    for x in mask3:G[x]=8*wedge(t,x)
    assert decode(G)==t
# Every isolated bit error is detected in every compatible syndrome.
for x in mask3:
    G=[0]*N
    G[x]=8
    assert decode(G) is None
print('decoder controls: all 256 exact syndromes and 56 isolated-bit rejections')
