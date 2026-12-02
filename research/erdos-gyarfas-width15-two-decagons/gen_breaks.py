from collections import Counter
from itertools import accumulate,product
def bgaps(B):return tuple((B[(i+1)%15]-B[i]-1)%30+1 for i in range(15))
def norm(G):
 H=G[::-1]
 return min((X+X)[i:i+15] for X in (G,H) for i in range(15))
c=set()
for b in product(range(2),repeat=15):
 B=sorted(i+15*j for i,j in enumerate(b))
 G=bgaps(B)
 if max(G)<=5:c.add(norm(G))
print(len(c),Counter(max(g) for g in c))
with open('breaks.txt','w') as f:
 for g in sorted(c):print(''.join(map(str,g)),file=f)
