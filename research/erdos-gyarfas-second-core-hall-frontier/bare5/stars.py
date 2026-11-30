from itertools import product
from fractions import Fraction
from collections import Counter
R=[252,198,168,114,84,30]
P=(4,8,16,32)
def hit(d,c,k):
 u,m,s=c
 assert u+m+s==d and 0<=k<=s,(d,c,k)
 return next((p for p in P if d+m+2*s+k<=p<=d+2*m+6*s),0)
labels=range(3)
F={}
for a,b in product(labels,repeat=2):
 states=[]
 for d in range(3,9):
  for u in range(1,d+1):
   for s in range(d-u+1):
    m=d-u-s
    if (d==3 and s==0) or any(x<((i==0)+(a==i)+(b==i)) for i,x in enumerate((u,m,s))):continue
    for f,g in product(range(1+(a==2)),range(1+(b==2))):
     for k in range(f+g,f+g+s-(a==2)-(b==2)+1):
      if not hit(d,(u,m,s),k):states.append((d,(u,m,s),k,f,g,Fraction(R[d-3],u)))
 states.append((0,(0,0,0),0,0,0,Fraction(0)))
 F[a,b]=states
def merge(A,labels,closed):
 if any(x[0]==0 for x in A):return True,0
 d=sum(x[0] for x in A) - (6 if closed else 2)
 C=[sum(x[1][i] for x in A) for i in range(3)]
 C[0]-=3 if closed else 1
 k=sum(x[2] for x in A)
 for i,label in enumerate(labels):
  C[label]-=1
  if label==2:
   flags=A[i][4]+A[(i+1)%len(A)][3]
   if flags==2:return False,-1
   k+=1-2*flags
 p=hit(d,C,k)
 return not p,p
best=0; W=[]; stat=Counter(); STL=set()
for a,b,c in product(labels,repeat=3):
 for A,B,C in product(F[a,b],F[b,c],F[c,a]):
  stat['raw']+=1
  if not all(merge((X,Y),[z],False)[0] for X,Y,z in ((A,B,b),(B,C,c),(C,A,a))):continue
  stat['pairs']+=1
  if not merge((A,B,C),[b,c,a],True)[0]:continue
  stat['triples']+=1
  STL.add(tuple(sorted((X[0],*X[1],X[2]) for X in (A,B,C))))
  v=A[-1]+B[-1]+C[-1]
  if v>best:best=v;W=[]
  if v==best:W.append((a,b,c,A,B,C))
assert best==282 and len(W)==3
assert stat=={"raw":1264837,"pairs":34235,"triples":25401}
STAR_TYPES=sorted(STL)
print("star palette",stat,"maximum",best,"histogram types",len(STAR_TYPES))
