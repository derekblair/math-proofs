from fractions import Fraction as F
from itertools import combinations,product
def inv_ones(A):
 n=len(A)
 D=[[F((i==j)+3*A[i][j]) for j in range(n)]+[F(1)] for i in range(n)]
 for k in range(n):
  idx=next(i for i in range(k,n) if D[i][k])
  D[k],D[idx]=D[idx],D[k]
  x=D[k][k]
  D[k]=[v/x for v in D[k]]
  for i in range(n):
   if i!=k and D[i][k]:
    x=D[i][k]
    D[i]=[a-x*b for a,b in zip(D[i],D[k])]
 return [r[-1] for r in D]
def prime(A):
 n=len(A)
 for size in range(2,n):
  for s in combinations(range(n),size):
   if all(all((A[u][a],A[a][u])==(A[u][s[0]],A[s[0]][u])for a in s)for u in range(n)if u not in s):
    return False
 return True
def saturated(A):
 n=len(A)
 for a,b in combinations(range(n),2):
  if not A[a][b] and not A[b][a]:
   if not any(A[a][x] and A[x][b]for x in range(n)) or not any(A[b][x] and A[x][a]for x in range(n)):return False
 return True
def trianglefree(A):
 n=len(A)
 return not any(A[a][b] and A[b][c] and A[c][a] for a,b,c in product(range(n),repeat=3))
def examine(A):
 x=inv_ones(A);y=inv_ones(list(zip(*A)))
 assert sum(x)==sum(y)
 return x,y
def arcs(A):
 return [(a,b)for a in range(len(A))for b in range(len(A))if A[a][b]]
def from_arcs(n,es):
 return [[int((a,b)in es)for b in range(n)]for a in range(n)]
def targets():
 for n in (4,5):
  E=list(combinations(range(n),2))
  for t in product(range(3),repeat=len(E)):
   A=from_arcs(n,{(a,b) if c==1 else (b,a) for (a,b),c in zip(E,t) if c})
   if prime(A) and trianglefree(A) and saturated(A):
    x,y=examine(A)
    if min(x+y)>0 and x!=y:
     print('independent left/right weights:',arcs(A),x,y,'sum',sum(x));return True
 return False
if __name__=='__main__':
 for n in (4,7,10,13):
  q=(n-1)//3
  D=from_arcs(n,{(i,(i+d)%n)for i in range(n)for d in range(1,q+1)})
  assert trianglefree(D) and saturated(D)
  x,y=examine(D);assert x==y==[F(1,n)]*n
  print(n,'sharp tilted circulant')
 for n,es,expected in [
  (6,[(0,4),(1,0),(1,2),(2,5),(3,1),(4,2),(4,3),(5,0),(5,3)],F(21,17)),
  (8,[(0,2),(1,0),(1,3),(2,4),(2,5),(2,6),(3,0),(3,7),(4,1),
      (4,3),(4,6),(5,1),(5,4),(6,1),(6,3),(6,7),(7,0),(7,5)],F(11503,10934)),
 ]:
  D=from_arcs(n,set(es))
  assert saturated(D) and prime(D) and trianglefree(D)
  assert all(any(D[v][b] and D[b][c] and D[c][u] for b,c in product(range(n),repeat=2)) for u,v in es)
  x,y=examine(D)
  assert min(x+y)>0 and x!=y and sum(x)==expected>1
  print(n,'positive unequal inverse vectors; sum=',sum(x))
 print('unequal canonical weights at small order found:',targets())
