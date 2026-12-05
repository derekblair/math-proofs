from fractions import Fraction as Q
from itertools import combinations
from verify4 import upper
v=[(-Q(1,3),3,Q(1,3)),(Q(2,3),-3,-Q(2,3)),(-1,9,-1),(4,-27,0),(Q(4,9),-2,-Q(1,9)),(0,1,0),(0,0,1)]
def plus(*xs):return tuple(sum(p)for p in zip(*xs))
def mul(x,a):return tuple(t*a for t in x)
def row(R):return plus(*(mul(x,b)for x,b in zip(v,R)),(-1,0,0))
def val(x,p):return x[0]+x[1]*p[0]+x[2]*p[1]
def cut(poly,edge):
 out=[]
 for a,b in zip(poly,poly[1:]+poly[:1]):
  n,m=val(edge,a),val(edge,b)
  if n>=0:out.append(a)
  if n*m<0:out.append(tuple((m*u-n*w)/(m-n)for u,w in zip(a,b)))
 return list(dict.fromkeys(out))
base=upper((((-1,-1,0,1),(-1,0,1,1)),((1,1,-1,-1),)),(-1,0,0,-1,0,-1))
W=plus(*v);eps=plus((1,0,0),mul(W,-1))
P=[(Q(0),Q(0)),(Q(1),Q(0)),(Q(1),Q(1)),(Q(0),Q(1))]
for r in [*map(row,base),eps,*[plus(mul(x,2),mul(eps,-1))for x in v]]:
 P=cut(P,r)
 # preserve degeneracy as polygon
print('base',P)
def recurse(P,k):
 for U in k:
  options=[row([1 if j in U else base[i][j]for j in range(7)])for i in U]
  if any(all(val(o,p)>=0 for p in P)for o in options):continue
  out=[]
  for o in set(options):
   p=cut(P,o)
   if p:out+=recurse(p,k)
  return out
 return [P]
polys=recurse(P,[U for j in range(2,7)for U in combinations(range(7),j)])
print('regions',len(polys));print(polys)
def A(p):
 w=[val(x,p)for x in v]; X,Y=w[4:6];Z=X+Y;e=1-sum(w)
 return 3*Z**2/2-e*Z/4+3*(X*w[3]+Y*(w[2]+w[3]))-Z
for p in polys:
 print([(A(x),sum(val(j,x)for j in v))for x in p])
expected={(Q(1,7),Q(1,7)),(Q(312,2185),Q(83,437)),(Q(11,78),Q(23,104))}
assert len(polys)==1 and set(polys[0])==expected
a3=plus((-11,81,0),mul(v[4],-3))
assert min(val(a3,z)for z in polys[0])==Q(1,104)>0
print('exact fixed-support polygon certifies α>3p1 everywhere')
