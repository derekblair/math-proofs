from functools import lru_cache
from itertools import combinations,product
from fractions import Fraction
T=range(3);P=list(combinations(T,2))
def run(a,c,b,neutral=False):
 X=list(range(3,3+a+c));Y=list(range(3+a+c,3+a+c+b));D=X+Y;n=3+a+c+b+int(neutral)
 p=[0]*n
 def ad(i,j):p[j]|=1<<i
 for G in (X,Y):
  for i,j in zip(G,G[1:]):ad(i,j)
 for i in X[:a]:ad(i,1);ad(i,2)
 for i in X[a:]:ad(i,2)
 for i in Y:ad(i,0);ad(i,1)
 if neutral:ad(X[0],n-1);ad(Y[0],n-1)
 full=(1<<n)-1
 def ext(q):
  @lru_cache(None)
  def V(s):
   if s==full:return 1
   return sum(V(s|1<<i) for i,e in enumerate(q) if not(s>>i&1) and not(e&~s))
  return V(0)
 z=ext(p);forward=[]
 for i,j in P:
  q=p.copy();q[j]|=1<<i;forward.append(ext(q))
 q=p.copy()
 for i in D:q[2]|=1<<i
 pin=z-ext(q)
 if all(3*x>=2*z for x in forward):
  assert pin*27<4*z
 return z,forward,pin
for l in range(3,19):
 found=[]
 for a,c,b in product(range(1,l),repeat=3):
  if a+c+b!=l:continue
  Z,H,p=run(a,c,b,True)
  if min(H)*3>2*Z and p:found.append((a,c,b,Z,H,p,Fraction(p,Z)))
 if found:
  print('witness',found);break
