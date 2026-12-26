from itertools import combinations
from random import Random
from collections import Counter
r=Random(942110)
for z in range(1400):
    U=r.sample(range(128),13-(z%2))
    S={2*x+r.randrange(2) for x in U}
    if len(S)==12:
        x=r.choice(sorted(S))
        S.add(x^1)
    E=Counter(a^b for a,b in combinations(S,2))
    P=Counter(a^b for a,b in combinations(U,2))
    for d in range(1,128):
        assert max(E[2*d],E[2*d+1])<=P[d]
    X=set(r.sample(sorted(U),r.randrange(len(U)+1)))
    for d in range(1,128):
        assert sum((x^d) in X for x in X)//2+len(U)-len(X)>=P[d]
print('1400 projected two-lift counts and known-subset bounds passed')
