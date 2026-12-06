"""Exact finite differential for a signed suffix XOR and one Walsh pivot."""
from functools import lru_cache
from itertools import combinations, product
from random import Random
from collections import Counter
rng=Random(562981)
checks=0
filters=Counter()
for _ in range(140):
    universe=1<<rng.randrange(2,5)
    S=sorted(rng.sample(range(universe),rng.randrange(3,min(universe,9)+1)))
    labels={x:rng.choice((-1,0,1)) for x in S}
    y=rng.randrange(universe)
    def signs(x):
        return (0,1) if labels[x]==0 else (int(labels[x]<0),)
    def df(x,sgn):
        return ((x&y).bit_count()^sgn)&1
    @lru_cache(None)
    def reach(i,n,q,b):
        if n==0: return 1 if (q,b)==(0,0) else 0
        if i==len(S) or min(n,q,b)<0 or b>n or q>n:return 0
        x=S[i]; a=reach(i+1,n,q,b)
        move=lambda z:sum(((z>>v)&1)<<(v^x) for v in range(universe))
        for s in signs(x):
            a|=move(reach(i+1,n-1,q-int(labels[x]==0),b-df(x,s)))
        return a
    for i in range(len(S)+1):
        for n in range(min(3,len(S)-i)+1):
            brute=Counter()
            for xs in combinations(S[i:],n):
                q=sum(labels[x]==0 for x in xs)
                v=0
                for x in xs:v^=x
                for ss in product(*(signs(x) for x in xs)):
                    b=sum(df(x,s) for x,s in zip(xs,ss,strict=True))
                    brute[q,b]|=1<<v
            for q,b in product(range(n+1),repeat=2):
                assert reach(i,n,q,b)==brute[q,b]
                checks+=1
            # Validate the union of matching suffix buckets against
            # an independently formed compatible recorded-left set.
            allowed={(l^rng.randrange(universe),q,b) for l,q,b in
                     product(range(universe),range(n+1),range(n+1)) if rng.randrange(7)==0}
            any_brute=any((bits>>v)&1 and (v,q,b) in allowed for (q,b),bits in brute.items() for v in range(universe))
            any_dp=any((reach(i,n,q,b)>>v)&1 for v,q,b in allowed)
            assert any_brute==any_dp
            filters[any_dp]+=1
print('terminal',checks,'exact masks;',sum(filters.values()),'joined controls; misses',filters[False])
