from itertools import product,combinations
from functools import lru_cache
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
T=[t for t in product((-1,0,1),repeat=3)if -1 in t and 1 in t]
def compat(a,b):
 return any(x==1 and y==-1 for x,y in zip(a,b)) and any(x==-1 and y==1 for x,y in zip(a,b))
def blocks():
 def types(m):return tuple(T[i]for i in range(len(T))if m>>i&1)
 def submasks(m):
  z=m
  while z:
   yield z
   z=(z-1)&m
 cm=[sum(1<<j for j,t in enumerate(T)if compat(s,t)) for s in T]
 cn=[(1<<len(T))-1]
 for m in range(1,1<<len(T)):
  bit=m&-m
  cn.append(cn[m^bit]&cm[bit.bit_length()-1])
 for a in range(1,1<<len(T)):
  for b in submasks(cn[a]):
   if b<=a:continue
   yield types(a),types(b)
   for c in submasks(cn[a]&cn[b]):
    if c>b:yield types(a),types(b),types(c)
def matrix(bl,S):
 members=[(i,t)for i,g in enumerate(bl)for t in g]
 n=3+len(members)
 if any(S[i][j] and S[j][k] and S[k][i]for i,j,k in product(range(3),repeat=3)):return
 # A separator vertex cannot point around any cycle of length 3 with other separator vertices.
 if any(S[i][j] and t[j]==-1 and t[i]==1 for _,t in members for i,j in product(range(3),repeat=2)):return
 # Optional saturation test for separator missing pairs: need a 2-path both ways.
 for i,j in product(range(3),repeat=2):
  if i!=j and not S[i][j] and not S[j][i]:
   if not any(S[i][k] and S[k][j]for k in range(3)) and not any(t[i]==-1 and t[j]==1 for _,t in members):return
 B=[[int(i==j)for j in range(n)]for i in range(n)]
 for i,j in product(range(3),repeat=2):B[i][j]+=3*S[i][j]
 for i,(g,t) in enumerate(members,3):
  for k,q in enumerate(t):
   if q==1:B[i][k]=3
   if q==-1:B[k][i]=3
  for j,(h,u) in enumerate(members,3):
   if i!=j and g==h and not any(a==-1 and b==1 for a,b in zip(t,u)):B[i][j]=3
 return B
def candidates():
 for bl in blocks():
  for s in product((-1,0,1),repeat=3):
   S=[[0]*3 for _ in range(3)]
   for (i,j),d in zip(combinations(range(3),2),s):
    if d==1:S[i][j]=1
    if d==-1:S[j][i]=1
   B=matrix(bl,S)
   if B is not None:yield bl,s,B
def reconstruct(y, B):
 # Float solver proposes, but exact checks determine every accepted result.
 for den in (100,1000,10000,100000,10000000):
  z=[F(float(a)).limit_denominator(den)for a in y]
  if sum(z)>=1 and min(z)>=0 and all(sum(xx*B[i][j]for i,xx in enumerate(z))<=1 for j in range(len(z))):
   return z
 raise AssertionError(('inexact dual',y,B))
if __name__=='__main__':
 count=0; bad=0; mins={}
 for bl,s,B in candidates():
  n=len(B)
  # maximize sum of dual vars under B^T y <=1, y>=0
  a=linprog(-np.ones(n), A_ub=np.array(B).T,b_ub=np.ones(n),method='highs')
  assert a.success
  count+=1
  if -a.fun <1-1e-8:
   bad+=1
   if bad<=10:print('relaxation has survivor',-a.fun,bl,s,flush=True)
  else:
   z=reconstruct(a.x,B)
   mins[len(bl)]=min(mins.get(len(bl),F(100)),sum(z))
 print(count,bad,mins)
