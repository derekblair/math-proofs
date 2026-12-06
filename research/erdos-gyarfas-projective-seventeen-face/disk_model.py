"""Every interior vertex of an innermost triangular disk is clean."""
from collections import Counter
from itertools import combinations_with_replacement
from model import K,types,nt,ix,D0
N=D0+len(K)
def z():return [0]*N
A=[]
for i,k in enumerate(K):
 for j,l in enumerate(K):
  r=z()
  for t,(a,p) in enumerate(types):
   if a==k:r[t]=-p[j]
  r[ix[tuple(sorted((k,l)))]]=1
  A.append(r)
R=[]
for j,l in enumerate(K):
 r=z()
 for t,(_,p) in enumerate(types):r[t]=p[j]
 for k in K:r[ix[tuple(sorted((k,l)))]]-=1
 r[D0+j]=-1
 R.append(r)
curv=z()
for t,(k,_) in enumerate(types):curv[t]=6-k
for i in range(len(K)):curv[D0+i]=-1
R.append(curv)
def cases():
 for labels in combinations_with_replacement(K,3):
  c=Counter(labels)
  U=A.copy(); B=[0]*len(A)
  for i,k in enumerate(K):
   r=z();r[D0+i]=1;U.append(r);B.append((k-3)*c[k])
   if c[k]:
    r=z();r[D0+i]=-1;U.append(r);B.append(-c[k])
  yield ','.join(map(str,labels)),U,B,R,[0]*len(R)
 # An entirely clean projective map has no boundary and Euler charge 6.
 U=A.copy();B=[0]*len(A)
 for i in range(len(K)):
  r=z();r[D0+i]=1;U.append(r);B.append(0)
 yield 'closed',U,B,R,[0]*(len(R)-1)+[6]
