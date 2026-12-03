from itertools import combinations
from collections import defaultdict
def edge(a,b):return tuple(sorted((a,b)))
def bases():
 yield 'K33',6,[(a,b)for a in range(3)for b in range(3,6)]
 yield 'cube',8,[(a,a^d)for a in range(8)for d in (1,2,4)if a<a^d]
 for q in (3,5):
  yield str(q)+'prism',2*q,sorted({edge(i,(i+1)%q)for i in range(q)}|{edge(i+q,(i+1)%q+q)for i in range(q)}|{(i,i+q)for i in range(q)})
def paths(n,T,labels,r):
 A=[[]for _ in range(n)]
 for a,b in T:A[a].append(b);A[b].append(a)
 X={0:(0,)*r};W=[0]
 for a in W:
  for b in A[a]:
   if b not in X:
    X[b]=tuple(x+y for x,y in zip(X[a],labels.get((a,b),(0,)*r)))
    W.append(b)
 return X if len(W)==n else None
def shape(n,T,P):
 A=[set()for _ in range(n)]
 for a,b in T+P:A[a].add(b);A[b].add(a)
 Q=[i for i,z in enumerate(A)if len(z)==1]
 for a in Q:
  if A[a]:
   b=A[a].pop();A[b].remove(a)
   if len(A[b])==1:Q.append(b)
 u,v=[a for a in range(n)if len(A[a])==3]
 L=[];used=set()
 for x in A[u]:
  if x in used:continue
  a,b,d=u,x,1
  while b not in (u,v):
   a,b=b,next(z for z in A[b]if z!=a);d+=1
  if b==u:used.add(a)
  L.append((b,d))
 if len(L)==3:return 'T',*sorted(d for _,d in L)
 R=next(d for a,d in L if a==v)
 H=next(d for a,d in L if a==u)
 M=sum(map(len,A))//2
 return 'B',R,*sorted((H,M-R-H))
def rank(V,p=3):
 B=[]
 for a in V:
  a=[x%p for x in a]
  for k,b in B:a=[(x-a[k]*y)%p for x,y in zip(a,b)]
  h=next((i for i,x in enumerate(a)if x),None)
  if h is None:continue
  d=pow(a[h],-1,p);B.append((h,tuple(d*x%p for x in a)))
 return len(B)
def data(n,E):
 E=sorted(E);r=len(E)-n+1
 forests=[T for T in combinations(E,n-1)if paths(n,T,{},r)is not None]
 X=forests[0];K={e:tuple(int(i==a)for i in range(r))for a,e in enumerate(e for e in E if e not in X)}
 K.update({(b,a):tuple(-i for i in v)for (a,b),v in list(K.items())})
 W=defaultdict(dict)
 for T in forests:
  V=paths(n,T,K,r)
  for P in combinations((e for e in E if e not in T),2):
   U=[]
   for a,b in P:U.append(tuple(x+y-z for x,y,z in zip(V[a],K.get((a,b),(0,)*r),V[b])))
   g=tuple(U[0][i]*U[1][j]-U[0][j]*U[1][i] for i,j in combinations(range(r),2))
   W[shape(n,T,P)].setdefault(g,(T,P))
 return X,W,r
if __name__=='__main__':
 known={('T',2,2,2),('T',2,2,4),('T',2,2,5),('T',2,3,3),('B',2,4,4),('T',1,2,2)}
 for name,n,E in bases():
  X,W,r=data(n,E)
  print(name,r,r*(r-1)//2,[(k,rank(V),len(V))for k,V in sorted(W.items())])
  print('known rank',rank(g for k,V in W.items()if k in known for g in V))
