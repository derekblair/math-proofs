from itertools import combinations,product
from fractions import Fraction as Q
from random import Random
rng=Random(39107)
def rank(M):
 A=[[Q(x) for x in row] for row in M];r=0
 for j in range(len(A[0])):
  k=next((k for k in range(r,len(A)) if A[k][j]),None)
  if k is None:continue
  A[r],A[k]=A[k],A[r]
  for k in range(r+1,len(A)):
   q=A[k][j]/A[r][j]
   A[k]=[x-q*y for x,y in zip(A[k],A[r])]
  r+=1
 return r
G=list(combinations(range(5),2));parts=[(a,b) for a in G for b in G if a<b and not (set(a)&set(b))]
assert len(parts)==15
entries=0;rawr=0;cooked=0;edits=0;tuples=0
for n in range(4,15,2):
 p=n//2; R=list(combinations(range(p),2));idx=list(range(n))
 s=[1]*p+[-1]*p
 def S(i,j):return 1+int(i==j)
 def Qapex(x,y):return sum(s[z]*S(x[0],z)*S(x[1],z)*S(y[0],z)*S(y[1],z) for z in idx)
 for I,J in parts:
  cut=[[Qapex(x,y) for y in R] for x in R]
  W=[[int(z in x) for z in range(p)] for x in R]
  assert all(cut[i][j]==4+sum(a*b for a,b in zip(W[i],W[j])) for i in range(len(R)) for j in range(len(R)))
  B=[[sum(
     s[z]*S(x[0],z)*S(x[1],z)*S(y[0],z)*S(y[1],z)*S(x[0],y[0])*S(x[1],y[0])*S(x[0],y[1])*S(x[1],y[1])
     for z in idx) for y in R] for x in R]
  assert all(B[i][j]==4+6*sum(a*b for a,b in zip(W[i],W[j]))+8*(i==j)
     for i in range(len(R)) for j in range(len(R)))
  assert rank(B)==len(R);assert rank(cut)== (1 if p==2 else p)
  A=[r[:] for r in B];ls=len(R);q=min(2,ls)
  for a,b in rng.sample(list(product(range(ls),repeat=2)),q):A[a][b]+=rng.choice((-23,-4,7))
  assert rank(A)>=ls-q
  entries+=ls*ls;rawr+=1;cooked+=1;edits+=1
 if n<=10:
  t=opp=0
  for x in product(idx,repeat=5):
   v=1
   for a in x:v*=s[a]
   for i,j in G:v*=S(x[i],x[j])
   t+=v;opp+=abs(v);tuples+=1
  assert t==0 and opp>0
print(dict(instances=6,orientationRanks=cooked,apexOnlyRanks=rawr,exactDerivedEntries=entries,editedMinorChecks=edits,literalSignedTuples=tuples))
