from itertools import combinations,product
from collections import Counter
H=[[(-1)**((a&x).bit_count()%2) for x in range(64)] for a in range(64)]
target=iter((32,64,16,48,32,24,32,16,48))
for t in range(2,7,2):
 for w in range(t//2+1):
    z=t-2*w;n=z+w
    lengths=Counter()
    for r in range(min(6,n-1)+1):
        B=(0,)+tuple(1<<i for i in range(r))
        for D in combinations([x for x in range(1<<r) if x not in B],n-r-1):
            for phase in product((-1,1),repeat=len(D)):
                S=B+D;v=(1,)*len(B)+phase
                length=(64>>r)*sum(sum(s*H[a][x] for s,x in zip(v,S))%3!=0 for a in range(1<<r))
                lengths[length]+=1
    assert min(lengths)==next(target)
    print(t,z,w,dict(sorted(lengths.items())),flush=True)
