from itertools import combinations
from opt4_predicate import test4,pow2
P=[S for S in combinations(range(2,26),4)
   if any(pow2(x) for x in S) and any(pow2(x+1) for x in S) and test4(S)]
assert len(P)==898
for S in P: print(*S)
