from fractions import Fraction as Q
from itertools import product, combinations
from random import Random
rng=Random(45950)
def inverse(A):
 k=len(A);Z=[list(map(Q,R))+[Q(i==j) for j in range(k)] for i,R in enumerate(A)]
 for j in range(k):
  p=next(i for i in range(j,k) if Z[i][j]);Z[j],Z[p]=Z[p],Z[j]
  u=Z[j][j];Z[j]=[x/u for x in Z[j]]
  for i in range(k):
   if i!=j:
    u=Z[i][j];Z[i]=[a-u*b for a,b in zip(Z[i],Z[j])]
 return [R[k:] for R in Z]
def rankscan(X,cap):
 b=[];p=[];I=[];G=[];coeff=[]
 for R in X:
  k=len(p);c=[sum(R.get(p[i],0)*I[i][j] for i in range(k)) for j in range(k)]
  norm=sum(x*x for x in R.values())-2*sum(x*sum(c[i]*b[i].get(j,0) for i in range(k)) for j,x in R.items())+sum(c[i]*G[i][j]*c[j] for i in range(k) for j in range(k))
  W=set(R).union(*(set(A) for A in b))
  nz=[j for j in W if R.get(j,0)!=sum(x*A.get(j,0) for x,A in zip(c,b))]
  assert (norm==0)==(not nz)
  if norm:
   if k==cap:return None
   j=min(nz);assert j not in p
   # Bordering update checked against independent rational elimination.
   a=[A.get(j,0) for A in b];v=[sum(I[i][t]*a[t] for t in range(k)) for i in range(k)]
   s=Q(R.get(j,0))-sum(c[i]*a[i] for i in range(k))
   I=[[I[i][j]+v[i]*c[j]/s for j in range(k)]+[-v[i]/s] for i in range(k)]+[[-c[j]/s for j in range(k)]+[1/s]]
   dots=[sum(x*A.get(j,0) for j,x in R.items()) for A in b]
   G=[A+[u] for A,u in zip(G,dots)]+[dots+[sum(x*x for x in R.values())]]
   p.append(j);b.append(R);c=[Q(0)]*k+[Q(1)]
   assert I==inverse([[A.get(t,0) for t in p] for A in b])
  coeff.append(c)
 for R,c in zip(X,coeff):
  assert all(R.get(j,0)==sum(x*A.get(j,0) for x,A in zip(c,b)) for j in set(R).union(*(set(A) for A in b)))
 return len(b)
ranks=0;split=0
for seq in range(150):
 n=2+rng.randrange(5);k=1+seq%6
 X=[]
 for i in range(n):
  R={}
  for j in range(n):
   if rng.randrange(5):R[j]=sum((i%k==t)*rng.randrange(-7,8) for t in range(k))
  X.append(R)
 r=rankscan(X,n)
 for cap in range(n+1):
  assert rankscan(X,cap)==(None if cap<r else r);ranks+=1
 S={}
 V=list(range(n))
 for i,j in combinations(range(5),2):
  S[i,j]={(x,y):rng.randrange(-3,4) for x,y in product(V,repeat=2) if rng.randrange(4)}
 ab=S[0,1]
 T={(x,y):sum((x,z) in S[0,i] and (y,z) in S[1,i] for i in range(2,5) for z in V) for x,y in ab}
 for cutoff in [0,1,3,8,20]:
  R={p:w for p,w in ab.items() if T[p]>cutoff}
  E={p:w for p,w in ab.items() if T[p]<=cutoff}
  assert sum(T[p] for p in E)<=len(E)*cutoff
  def literal(acc):
   ans=0
   for a,b in acc:
    for C in product(V,repeat=3):
     X=[a,b,*C];w=acc[a,b]
     for (i,j),W in S.items():
      if (i,j)!=(0,1):w*=W.get((X[i],X[j]),0)
     ans+=w
   return ans
  assert literal(ab)==literal(R)+literal(E)
  split+=1
delta=Q('.3');rho=Q('.25'); b=(11+6*delta)/27
assert 1+2*b==Q(1,4)+Q(11,8)*(1-b)+Q(3,4)*(1+delta)
assert 1+2*b<Q('1.9482')
assert Q('1.6727')+rho < Q('1.9482')
assert 1+2*rho <= Q(3,2)
print('PASS',ranks,'rank-cap tests,',split,'signed heavy/low splits; exact exponent comparisons')
