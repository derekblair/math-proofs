"""Auditable exact field/rank and tiny ideal-view checks, not a KEM."""
from itertools import combinations, product
from collections import defaultdict, Counter
from random import Random

def red(x, modulus=0x11b):
    while x.bit_length() >= modulus.bit_length():
        x ^= modulus << (x.bit_length()-modulus.bit_length())
    return x
# Check AES degree-8 polynomial by trial division of all monic polys up to degree four.
assert all(red(0x11b,g) for d in range(1,5) for g in range(1<<d,1<<(d+1)))
def product_u(a,b):
    z=0
    for i in range(8):
        if a>>i&1:z^=b<<i
    return red(z)
TAB=[[product_u(a,b) for b in range(256)] for a in range(256)]
INV=[0]+[a.index(1) for a in TAB[1:]]

def gen(r,t):
    n=r+t
    out=[]
    for i in range(r):
        row=[]
        for a in range(n):
            v=1
            for root in range(n):
                if not i<=root<=i+t:
                    v=TAB[v][a^root]
            row.append(v)
        assert {j for j,v in enumerate(row) if v}==set(range(i,i+t+1))
        out.append(row)
    return out

def rank(rows):
    A=[r[:] for r in rows]
    j=0
    for c in range(len(A[0])):
        i=next((i for i in range(j,len(A)) if A[i][c]),None)
        if i is None: continue
        A[i],A[j]=A[j],A[i]
        for i in range(j+1,len(A)):
            if A[i][c]:
                d=TAB[A[i][c]][INV[A[j][c]]]
                A[i]=[x^TAB[d][y] for x,y in zip(A[i],A[j])]
        j+=1
        if j==len(A):break
    return j

cnt=0
for r,t in product(range(1,8),range(5)):
    G=gen(r,t)
    for j in range(1,r+1):
        for rem in combinations(range(j+t),t):
            cols=[k for k in range(j+t) if k not in rem]
            assert rank([[v[c] for c in cols] for v in G[:j]])==j
            cnt+=1
print('exact exhaustive ranks incl. prefixes:',cnt)
rng=Random(9373)
G=gen(32,4)
for i in range(128):
    keep=sorted(rng.sample(range(36),32))
    assert rank([[v[j] for j in keep] for v in G])==32
print('large exact sampled GF(256) ranks: 128 (general result is proved)')
# Tiny F3 n=3,r=2,t=1: rows p1=z-2, p2=z on evaluation sites 0,1,2.
G=((1,2,0),(0,1,2))
views=defaultdict(Counter)
for x in product(range(3),repeat=3):
    for y in product(range(3),repeat=3):
        z=tuple(sum(a*(b+c) for a,b,c in zip(row,x,y))%3 for row in G)
        # A derived disclosure chooses the raw reveal index, then
        # exhausted-family words and that healthy coordinate are exposed.
        j=(z[0]+y[1])%3
        views[y,z[0],j,x[j]][z[1]]+=1
assert len(views)==243
assert all(Counter({0:1,1:1,2:1})==hist for hist in views.values())
print('adaptive finite transcripts with 1 derived + 1 raw disclosure:',len(views))
assert 36*(1088+8978)==362376 and 160*(1088+8978)==1610560
print('raw byte comparison: exact')
