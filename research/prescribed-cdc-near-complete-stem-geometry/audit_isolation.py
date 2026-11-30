from itertools import combinations,permutations,product
from functools import cache
from fractions import Fraction
from collections import Counter
E=tuple(combinations(range(6),2))[1:]
Q=tuple((0,*z) for z in product(range(4),repeat=5) if any(z))
F=tuple(tuple((0,2,1,3)[z[x]^z[y]] for x,y in E) for z in Q)
rot=tuple(tuple(E.index(tuple(sorted((g[a],g[b])))) for a,b in E)
          for g in ((0,1)+p for p in permutations(range(2,6))))+tuple(
          tuple(E.index(tuple(sorted((g[a],g[b])))) for a,b in E)
          for g in ((1,0)+p for p in permutations(range(2,6))))
Z={min(tuple(sorted(m[i] for i in S)) for m in rot) for S in combinations(range(14),5)}
@cache
def trivial(p):
 p=tuple(x for x in p if x)
 k=len(p);z=0
 for x in p:z^=x
 if k<2:return Fraction(1,3 if k else 1)
 return Fraction(1,3*(1<<(k-2+bool(z or k>=3 and len(set(p))==1))))
bounds=[]
for S in sorted(Z):
 T=set(S)
 u=Fraction(0)
 for f in F:
  kept=tuple(c for j,c in enumerate(f) if j not in T)
  n=sum(bool(f[j]) for j in S)
  u+=min(trivial(f),Fraction(3,8)**n*trivial(kept))
 bounds.append(u)
assert max(bounds)==Fraction(49102800814080,52776558133248)<1
print('independent 5-path isolation maximum',max(bounds),'from',len(Z),'label orbits')
