from itertools import product
from functools import lru_cache
from collections import Counter
from pathlib import Path
P=(4,8,16,32)
def hit(d,c,k):
 u,m,s=c
 return any(d+m+2*s+k<=p<=d+2*m+6*s for p in P)
@lru_cache(None)
def states(z,a,b):
 N=Counter((z,a,b));L=[]
 for d in range(3,9):
  for u in range(N[0],d+1):
   for s in range(N[2],d-u-N[1]+1):
    m=d-u-s
    if d==3 and s==0:continue
    for h,f,g in product(range(1+(z==2)),range(1+(a==2)),range(1+(b==2))):
     for k in range(h+f+g,h+f+g+s-N[2]+1):
      if not hit(d,(u,m,s),k): L.append((d,(u,m,s),k,h,f,g))
 for h in range(1+(z==2)):L.append((0,(0,0,0),0,h,0,0))
 return L
def merge(A,z,E,triple):
 if any(x[0]==0 for x in A):return True
 d=sum(x[0] for x in A)-(6 if triple else 2)
 C=[sum(x[1][i] for x in A)for i in range(3)];C[z]-=(3 if triple else 1)
 k=sum(x[2] for x in A)
 flags=sum(x[3] for x in A)
 if z==2:k+=(-flags if triple else 1-2*flags)
 for i,p in enumerate(E):
  C[p]-=1
  if p==2:
   f=A[i][5]+A[(i+1)%len(A)][4]
   if f==2:return False
   k+=1-2*f
 assert sum(C)==d and 0<=k<=C[2]
 return not hit(d,C,k)
TYPE=[]
for z in range(3):
 S=set();np=0
 for a,b,c in product(range(3),repeat=3):
  for A,B,C in product(states(z,a,b),states(z,b,c),states(z,c,a)):
   if z==2 and sum(v[3]for v in (A,B,C))!=1:continue
   if not all(merge((X,Y),z,(p,),False)for X,Y,p in [(A,B,b),(B,C,c),(C,A,a)]):continue
   if not merge((A,B,C),z,(b,c,a),True):continue
   S.add(tuple(sorted((v[0],*v[1],v[2]) for v in (A,B,C))));np+=1
 TYPE.append(sorted(S));print(z,'stars',np,'types',len(S),flush=True)
