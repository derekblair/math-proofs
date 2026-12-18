from itertools import combinations
from random import Random
rng=Random(74420)
size=16
perm=lambda x: (x&12)|((x&1)<<1)|((x&2)>>1)
P=list(map(perm,range(size)))
seen=0
for trial in range(120):
    F={}
    for x in range(size):
        if x not in F:
            F[x]=F[P[x]]=rng.choice([-1,0,1])
    k=rng.randrange(2,8)
    l=k//2
    qmax=rng.randrange(k-l+1)
    target=rng.choice([x for x in range(size) if x==P[x]])
    S=sorted(range(size),key=lambda x:(F[x]==0,x))
    order={x:i for i,x in enumerate(S)}
    key=lambda xs:tuple(sorted(order[x] for x in xs))
    def canon(xs):return min(key(xs),key(P[x] for x in xs))
    brute=set()
    early=set()
    for row in combinations(S,k):
        if sum(F[x]==0 for x in row)>qmax:continue
        xor=0
        for x in row:xor^=x
        if xor!=target:continue
        brute.add(canon(row))
        if any(F[x]==0 for x in row[:l]):continue
        if all(key(row[:d])==canon(row[:d]) for d in range(1,l+1)):
            early.add(canon(row))
        seen+=1
    assert brute==early,(trial,k,qmax,target,len(brute),len(early))
print("terminal trials",trial+1,"budget and XOR admissible tuples",seen)
