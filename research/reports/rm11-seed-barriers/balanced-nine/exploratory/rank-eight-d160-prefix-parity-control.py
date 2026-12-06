#!/usr/bin/env python3
from itertools import product
import random
R=random.Random(160)
faces=[[x for x in range(64) if x&M==x] for M in range(64)]
def mob(v,M):return sum((-1)**((M^x).bit_count())*v[x] for x in faces[M])
def chi(x,y):return 1-2*((x&y).bit_count()&1)
def quad(y):
    return ((y&3)==3)^((y&12)==12)^((y&48)==48)
for trial in range(512):
    j=R.randrange(128)
    eta=[quad(y)^((y&(j&63)).bit_count()&1)^(j>>6) for y in range(64)]
    loss=R.randrange(21)
    terms=[(R.randrange(64),R.randrange(2)) for j in range(loss)]
    target=[(eta[y]+loss*quad(y))%2 for y in range(64)]
    jactual=[(target[y]-sum(quad(y)^((x&y).bit_count()&1)^c for x,c in terms))%2 for y in range(64)]
    for M in range(64):
        d=M.bit_count()
        if d>=2:assert (mob(eta,M)-mob(jactual,M))%2==0
        if d>=4:assert (mob(eta,M)-mob(jactual,M))%4==0
# Construct positive integer inverses as sums of delta masses, canceling to be divisible by four.
for trial in range(256):
    x,y=R.sample(range(64),2)
    c=[0]*64;c[x]=c[y]=2
    D=[(chi(x,w)+chi(y,w))//2 for w in range(64)]
    # Add an integer Fourier term while keeping D between -2 and +2.
    z=R.randrange(64);c[z]+=4
    D=[v+chi(z,w) for w,v in enumerate(D)]
    assert all(4*D[y]==sum(c[x]*chi(x,y) for x in range(64)) for y in range(64))
    odd=[v%2 for v in c]
    mask=R.randrange(64)
    ref=[(v%2)^((mask&i).bit_count()&1) for i,v in enumerate(D)]
    e=[(v>>1)&1 for v in D]
    for M in range(64):
        d=M.bit_count()
        if d>=4:
            rhs=(-1)**d*(1<<(d-2))*sum(odd[x] for x in range(64) if x&M==M)
            assert (mob(ref,M)+2*mob(e,M)-rhs)%4==0
print('512 randomized prefix affine-difference controls; 256 direct Fourier-positive controls')
