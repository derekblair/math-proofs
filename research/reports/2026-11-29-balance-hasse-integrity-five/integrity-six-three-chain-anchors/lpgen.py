from fractions import Fraction as F
from itertools import combinations,permutations
from math import lcm
def solve(M):
 n=len(M);A=[[F(x) for x in row] for row in M]
 for i in range(n):
  j=next((j for j in range(i,n) if A[j][i]),None)
  if j is None:return
  A[i],A[j]=A[j],A[i]
  z=A[i][i];A[i]=[x/z for x in A[i]]
  for j in range(n):
   if j!=i and A[j][i]:
    z=A[j][i];A[j]=[x-z*y for x,y in zip(A[j],A[i])]
 return tuple(a[-1] for a in A)

def vertices(L,maj):
 m=len(L);rows=[tuple(int(j==i) for j in range(m))+(0,) for i in range(m)]
 rows.extend(tuple(int(P.index(a)<P.index(b)) for P in L)+(F(2,3),) for a,b in combinations(maj,2))
 V=set()
 for S in combinations(rows,m-1):
  o=solve([(1,)*m+(1,)]+list(S))
  if o is not None and all(sum(x*y for x,y in zip(v,o))>=v[-1] for v in rows):V.add(o)
 return tuple(V)

cases=( ((),(0,1,2)), (((0,1),),(0,1,2)), (((0,1),),(0,2,1)), (((0,2),(1,2)),(0,1,2)), (((0,1),(1,2)),(0,1,2)))
for i,(E,M) in enumerate(cases):
 O=list(permutations(range(3)));L=[p for p in O if all(p.index(x)<p.index(y) for x,y in E)]
 W=vertices(L,M)
 with open(f'lp{i}','w') as f:
  for r in sorted(W):
   d=lcm(*(x.denominator for x in r));q=dict(zip(L,r));print(d,*[int(d*q.get(p,0)) for p in O],file=f)
