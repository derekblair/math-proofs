from itertools import product
from collections import Counter
A=set()
for z in product(range(2),repeat=15):
 B=sorted(i+15*j for i,j in enumerate(z))
 G=tuple((B[(k+1)%15]-B[k]-1)%30+1 for k in range(15))
 if max(G)>6:continue
 A.add(min((X+X)[j:j+15] for X in (G,G[::-1]) for j in range(15)))
assert len(A)==478 and Counter(max(x) for x in A)=={2:1,3:33,4:157,5:167,6:120}
for x in sorted(A):print(''.join(map(str,x)))
