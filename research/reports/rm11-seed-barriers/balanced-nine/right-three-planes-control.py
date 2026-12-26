from itertools import product
from random import Random
rng=Random(808747)
lim=(1<<128)-1
def add(a,m):
    lo,mid,hi=a
    c0=lo&m
    c1=mid&c0
    return lo^m,mid^c0,hi^c1
def one(a,b):
    lo,mid,hi=a
    return (lo if b&1 else lo^lim)&(mid if b&2 else mid^lim)&(hi if b&4 else hi^lim)
def check(seq):
    p=(0,0,0)
    a=[0]*128
    for m in seq:
        p=add(p,m)
        for y in range(128):a[y]+=m>>y&1
        for b in range(8):
            assert one(p,b)==sum((x==b)<<y for y,x in enumerate(a))
for seq in product((0,lim),repeat=6):
    check(seq)
for _ in range(2400):
    check([rng.getrandbits(128) for _ in range(6)])
print('terminal 64 scalar sequences and 2400 packed sequences, every prefix and all eight classes')
