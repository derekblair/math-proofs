"""Exact check of the tight fibre-amplitude sieve at 25 spectral points."""
from itertools import product
from collections import Counter

for Q in (2,4):
    assert 16%Q==0
    sizes=[16//Q+1]+[16//Q]*(Q-1)
    for L in (1,3,5,7):
        admissible=Counter()
        normalized=set()
        checked=0
        for v in product(*(range(-n,n+1,2) for n in sizes)):
            vals=[sum((-1 if (x&y).bit_count()%2 else 1)*a
                      for x,a in enumerate(v)) for y in range(Q)]
            M=max(map(abs,vals))
            if M<=3 and all(w%4==1 for w in vals):
                normalized.add(v)
            if L<=3:
                assert (M<=L)==(sum(map(abs,v))<=L)
            if M<=L:
                admissible[tuple(map(abs,v))]+=1
            checked+=1
        print(Q,L,checked,sum(admissible.values()),len(admissible))
        if L<=3:
            print(sorted(admissible.items()))
        if L==3:
            expected={(1,)+(0,)*(Q-1),(-3,)+(0,)*(Q-1)}
            for j in range(1,Q):
                for sign in (-2,2):
                    v=[-1]+[0]*(Q-1)
                    v[j]=sign
                    expected.add(tuple(v))
            assert normalized==expected
            print('normalized',sorted(normalized))
