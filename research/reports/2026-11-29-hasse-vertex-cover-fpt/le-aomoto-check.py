from itertools import combinations
from fractions import Fraction as F
from math import prod,factorial
def mm(a,b):return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]
def inv(A):
 n=len(A);a=[list(map(F,r))+[F(i==j) for j in range(n)] for i,r in enumerate(A)]
 for j in range(n):
  k=next(i for i in range(j,n) if a[i][j]);a[j],a[k]=a[k],a[j];x=a[j][j];a[j]=[v/x for v in a[j]]
  for i in range(n):
   if i!=j:
    x=a[i][j];a[i]=[u-x*v for u,v in zip(a[i],a[j])]
 return [r[n:] for r in a]
def det(a):
 if len(a)==1:return a[0][0]
 return sum((-1)**i*x*det([r[:i]+r[i+1:] for r in a[1:]]) for i,x in enumerate(a[0]))
def solve(C,N,steps=None):
 # forms as affine coefficient tuples; C[0]=1; C[1:h+1] gap coords; C[-1]=1-sum.
 h=len(C[0])-1;q=len(C)-1;inds=list(range(q+1))
 J=[(0,)+I for I in combinations(range(1,q),h)]
 minors=lambda T:det([C[i] for i in T])
 def inner(X,Y,a):
  A,B=set(X),set(Y)
  sg=lambda I: (-1)**sum(i>j for k,i in enumerate(I) for j in I[k+1:])
  if A==B:return sg(X)*sg(Y)*F(sum(a[j] for j in A),prod(a[j] for j in A))
  if len(A&B)!=h:return F(0)
  p=sorted(A).index(next(iter(A-B)));z=sorted(B).index(next(iter(B-A)))
  return sg(X)*sg(Y)*F((-1)**(p+z),prod(a[j] for j in A&B))
 def mat(I,J,a):return [[inner(A,B,a) for B in J] for A in I]
 def moment(A,T):
  d={(0,)*h:F(1)}
  for j in inds[1:]:
   for _ in range(A[j]-(j in T)):
    e={}
    for k,z in d.items():
     for i,c in enumerate(C[j]):
      v=list(k)
      if i:v[i-1]+=1
      v=tuple(v);e[v]=e.get(v,0)+z*c
    d=e
  return minors(T)*sum(z*F(prod(factorial(x) for x in p),factorial(sum(p)+h)) for p,z in d.items())
 a=[-q]+[1]*q
 v=[[moment(a,T)] for T in J]
 for i,m in enumerate(N,h+1):
  for _ in range(m-1):
   b=a[:];b[0]-=1;b[i]+=1
   Q=[tuple(q if z==i else z for z in T) for T in J]
   P=[tuple(i if z==0 else z for z in T) for T in Q]
   D=[F(minors(T),minors(S)) for T,S in zip(P,Q)]
   tmp=mm(mat(Q,J,a),mm(inv(mat(J,J,a)),v))
   tmp=[[x*y] for x,[y] in zip(D,tmp)]
   v=mm(mat(J,J,b),mm(inv(mat(P,J,b)),tmp))
   assert [x[0] for x in v]==[moment(b,T) for T in J],(i,N,v,[moment(b,T) for T in J])
   a=b
 return v[0][0]
if __name__=='__main__':
 c=0
 for H in (1,2,3):
  from random import Random
  r=Random(H)
  for d in (1,2,3):
   for _ in range(4):
    while True:
     C=[(1,)+(0,)*H]+[tuple(int(i==j) for j in range(H+1)) for i in range(1,H+1)]
     C += [(r.randrange(1,8),)+tuple(r.randrange(1,16) for j in range(H)) for i in range(d)]
     C += [(1,)+(-1,)*H]
     if all(det(c)!=0 for c in combinations(C,H+1)):break
    solve(C,[r.randrange(1,5) for _ in range(d)]);c+=1
 print(c,'exact contiguity trajectories')

def poset_count(P,H):
 from itertools import permutations
 d=len(H);n=len(P);V=set(range(n))-set(H)
 if not d:return factorial(n)
 total=0
 for order in permutations(H):
  if any(P[v]>>w&1 for i,v in enumerate(order) for w in order[i+1:]): continue
  typ={}
  for v in V:
   lo=max((i+1 for i,u in enumerate(order) if P[v]>>u&1),default=0)
   hi=min((i+1 for i,u in enumerate(order) if P[u]>>v&1),default=d+1)
   assert lo<hi
   B=tuple(int(lo<=i<hi) for i in range(d+1))
   typ[B]=typ.get(B,0)+1
  if not typ:total+=1;continue
  B=list(typ);N=list(typ.values());b=sum(N)
  # Positive generic coefficient target in barycentric coordinates.
  from random import Random
  rr=Random(19437)
  affine=lambda z:(z[-1],)+tuple(z[i]-z[-1] for i in range(d))
  facets=[(1,)+(0,)*d]+[tuple(int(i==j) for j in range(d+1)) for i in range(1,d+1)]
  last=(1,)+(-1,)*d
  while True:
   C=[[rr.randrange(1,40) for t in row] for row in B]
   if all(det(c) for c in combinations(facets+[affine(x) for x in C]+[last],d+1)):break
  vals=[]
  for j in range(1,b+2+(d+1)*len(list(combinations(range(len(B)+d+2),d+1)))):
   v=F(j,b+3+(d+1)*len(list(combinations(range(len(B)+d+2),d+1))))
   rows=[tuple((1-v)*a+v*t for a,t in zip(bb,cc)) for bb,cc in zip(B,C)]
   if not all(det(c) for c in combinations(facets+[affine(x) for x in rows]+[last],d+1)):continue
   integral=sum(solve(facets+[affine(tuple(x[i] for i in perm)) for x in rows]+[last],N) for perm in [tuple(i for i in range(d+1) if i!=t)+(t,) for t in range(d+1)])
   vals.append((v,integral))
   if len(vals)==b+1:break
  assert len(vals)==b+1
  total+=sum(y*prod(-t/(v-t) for t,_ in vals if t!=v) for v,y in vals)*factorial(n)
 return total
if __name__=='__main__':
 from functools import lru_cache
 from random import Random
 r=Random(569)
 for c in range(24):
  n=4+int(c%3==0);H=list(range(1,1+(1+(c%2))));A=set(range(n))-set(H);P=[0]*n
  # Build an antichain outside H; constrain it all upward to H and only
  # add arbitrary edges inside H, so taking closure cannot make A comparable.
  for j in sorted(H):
   for i in sorted(set(range(n))-set(H)):
    if r.randrange(2):P[j]|=1<<i
   for i in range(1,j):
    if r.randrange(2):P[j]|=1<<i|P[i]
  @lru_cache(None)
  def f(S):
   if S==(1<<n)-1:return 1
   return sum(f(S|1<<i) for i in range(n) if not S>>i&1 and not P[i]&~S)
  assert poset_count(P,H)==f(0)
 for P,H in [([0,1,3],[1]),([0,1,3,7,15],[1,3]),([0,1,1,7,15],[0,3])]:
  @lru_cache(None)
  def f(S):
   if S==(1<<len(P))-1:return 1
   return sum(f(S|1<<i) for i in range(len(P)) if not S>>i&1 and not P[i]&~S)
  assert poset_count(P,H)==f(0)
 print('27 exact end-to-end poset integrations, including three cover-only examples')
