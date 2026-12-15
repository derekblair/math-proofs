from fractions import Fraction as Q
from verify4 import upper
from itertools import combinations
types=(((-1,-1,0,1),(-1,0,1,1)),((1,1,-1,-1),))
s=(-1,0,0,-1,0,-1)
B=upper(types,s)
rev=tuple(tuple(tuple(-x for x in t)for t in c)for c in types)
BT=upper(rev,tuple(-a for a in s))
x=[Q(t,30590)for t in (4607,3893,3641,4397,4292,4369,5090)]
y=[x[j]for j in (3,2,1,0,5,4,6)]
W=sum(x);assert W==sum(y)==Q(4327,4370)<1
def dot(r,w):return sum(v*a for v,a in zip(r,w))
for w,M in ((x,B),(y,BT)):
 assert min(w)>=(1-W)/2 and all(dot(r,w)>=1 for r in M)
 assert all(dot(M[i],w)==1 for i in (0,1,2,3,6))
 for k in range(2,7):
  for U in combinations(range(7),k):
   assert any(dot([1 if j in U else M[i][j]for j in range(7)],w)>=1 for i in U)
 P=sum(w[4:6])
 ext=sum(w[i]*sum(M[i][j]*w[j]for j in range(4))for i in (4,5))
 assert Q(3,2)*P**2-(1-W)*P/4+ext>=P
for C in [(4,5),(6,)]:
 assert sum(y[i]-x[i]for i in C)==sum(y[i]*x[j]*B[i][j]-y[j]*x[i]*B[j][i]for i in C for j in range(4))
r=1-sum(B[4][j]*x[j]for j in range(4))
t=1-sum(B[j][4]*y[j]for j in range(4))
d=(r*y[4]-t*x[4])/3
assert -y[5]*x[4]<=d<=y[4]*x[5]
print('exact P4 relaxation survives both weights, their common sum, boundary flux, and coarse density, W=',W)
