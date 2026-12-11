from itertools import combinations
from functools import reduce
from operator import xor
from collections import Counter

def chi(x,y):
    return 1-2*((x&y).bit_count()%2)
def H(a):
    a=a[:]
    d=1
    while d<len(a):
        for j in range(len(a)):
            if not j&d:
                a[j],a[j|d]=a[j]+a[j|d],a[j]-a[j|d]
        d*=2
    return a

a=[(9-2*x.bit_count())%3-1 for x in range(128)]
A=H(a)
palette={12,-4,-20,-36}
rows=[
    ((1,2,12,48,63),(0,1)),
    ((1,6,24,96,127),(0,4)),
    ((1,2,4,24,31),(0,1,2)),
    ((1,2,4,56,63),(0,1,2)),
    ((1,2,12,112,127),(0,1,4)),
]
for X,paired in rows:
    sig=[chi(x,127)*(1 if i<4 else -1) for i,x in enumerate(X)]
    assert all((0 if j in paired else sig[j])==a[x] for j,x in enumerate(X))
    D=[2*A[y]-6*sum(s*chi(x,y) for x,s in zip(X,sig)) for y in range(128)]
    misses=sum(v not in palette and -v not in palette for v in D)
    if len(paired)==3:
        assert misses==2
    else:
        assert misses==0
        W=H([1 if v in palette else -1 for v in D])
        assert all(W[X[j]]==0 for j in paired)
print("Five paired peak patterns excluded.")

for r in [4,5]:
    total=0
    for ex in combinations((x for x in range(1<<r) if x.bit_count()>=2),7-r):
        F=(0,*(1<<j for j in range(r)),*ex)
        if reduce(xor,F):
            continue
        total+=1
        S=set(F)
        if r==4:
            periods=[v for v in range(1,16) if {x^v for x in F}==S]
            assert len(periods)==1
        else:
            partitions=[P for P in combinations(F,4) if not reduce(xor,P)]
            assert len(partitions)==2 and not set(partitions[0])&set(partitions[1])
    assert total==10
print("All XOR-zero normalized rank-four and rank-five shapes classified.")
