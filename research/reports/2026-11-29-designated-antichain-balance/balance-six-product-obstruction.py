"""Exact six-label product tilt obstruction, not a poset realization."""
from itertools import combinations, permutations
from fractions import Fraction
T=range(6); pairs=list(combinations(T,2))
A={(1,2):8,(4,1):31}
B={(0,5):128,(3,5):59}
total=0; signed=[0]*len(pairs)
for w in permutations(T):
    k=A.get(tuple(w[:2]),1)*B.get((w[-1],w[-2]),1)
    total+=k
    for h,(i,j) in enumerate(pairs):
        signed[h]+=k*(1 if w.index(i)<w.index(j) else -1)
m=min(map(abs,signed))
assert total==19738 and m==6762 and 3*m>total
# If actual, fix ordered penultimate/last 2,0, for which B=1.
# All four available first choices have all continuations >=1.
# The marked-gap heavy-first lemma gives C>=1/18.
# A_43=1 gives S_4<=1 and C<=1; A_14=1 is the reverse cell.
# But A_41=31, contradicting W^2 C <= 4(C+S)^2 W_reverse.
assert 31**2>288
print("Z, signed counts, min absolute bias:",total,signed,Fraction(m,total))
