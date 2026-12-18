"""Exact orbit count by cycle polynomials, independent of atlas generation."""
from collections import Counter
from pathlib import Path
from sys import argv

base, group=map(Path,argv[1:])
_,*d=base.read_text().split()
F=list(map(int,d[:64]))*2
Z=[x for x in range(128) if not F[x]]
G=[tuple(map(int,l.split())) for l in group.read_text().splitlines()]
assert len(G)==144 and len(set(G))==144 and len(Z)==46
positions={x:i for i,x in enumerate(Z)}
# Precompute masks for the seven affine shear coefficients.
shears=[[64*((a&(x|64)).bit_count()%2) for x in range(128)] for a in range(128)]
count=Counter()
for g in G:
    x0=[g[x&63]|(x&64) for x in Z]
    for mask in shears:
        f=[positions[z^mask[z]] for z in x0]
        seen=0;cy=Counter()
        for i in range(46):
            if (seen>>i)&1:continue
            x=i;k=0
            while not (seen>>x)&1:
                seen|=1<<x
                x=f[x];k+=1
            assert x==i and k>0
            cy[k]+=1
        count[tuple(sorted(cy.items()))]+=1
assert sum(count.values())==144*128
nums=[0]*7
for cycle,mul in count.items():
    p=[1]+[0]*6
    for length,num in cycle:
        for _ in range(num):
            for q in range(6,length-1,-1):
                p[q]+=2*p[q-length]
    for q,v in enumerate(p):nums[q]+=v*mul
assert all(n%(144*128)==0 for n in nums)
from math import comb
for q,n in enumerate(nums):
    print(q,2**q*comb(46,q),n//(144*128))
print('distinct cycle distributions',len(count))
