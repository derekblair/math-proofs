from itertools import product,combinations
from pathlib import Path
V=list(product(range(3),repeat=2))
f=lambda a,b,d:tuple((x+d*y)%3 for x,y in zip(a,b))
T=sorted((V.index(f(y,x,-1)),V.index(x),V.index(y),V.index(f(x,y,1))) for x,y in product(V,repeat=2))
assert all(len({(t[i],t[j])for t in T})==81 for i,j in combinations(range(4),2))
Path('scalar.TD').write_text(''.join(' '.join(map(str,t[1:]))+'\n'for t in T))
