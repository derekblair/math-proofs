from itertools import product,combinations
from pathlib import Path
for a in (1,4,7):
 R=sorted(((y-a*x)%9,x,y,(x+y)%9)for x,y in product(range(9),repeat=2))
 assert all(len({(r[i],r[j])for r in R})==81 for i,j in combinations(range(4),2))
 Path(f'cyclic_{a}.TD').write_text(''.join(' '.join(map(str,u[1:]))+'\n'for u in R))
