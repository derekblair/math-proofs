from itertools import combinations,product
from collections import Counter
p=7;n=10
def edge(i,j):return tuple(sorted((i,j)))
E=sorted({edge(i,(i+1)%5)for i in range(5)}|{edge(i+5,(i+2)%5+5)for i in range(5)}|{(i,i+5)for i in range(5)})
T={(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,8),(4,9)}
C=[e for e in E if e not in T]
V={}
for i,(a,b) in enumerate(C):
 V[a,b]=tuple(int(j==i)for j in range(6));V[b,a]=tuple(-x for x in V[a,b])
Z=(0,)*6
Theta=set()
for W in combinations(E,8):
 A=[set()for _ in range(10)]
 for a,b in W:A[a].add(b);A[b].add(a)
 d=sorted(len(z)for z in A)
 if d!=[0,0,0,2,2,2,2,2,3,3]:continue
 a,b=[i for i,v in enumerate(A)if len(v)==3]
 P=[]
 for j in A[a]:
  z=(a,j);X=Z
  while True:
   e,f=z[-2:]
   X=tuple(x+y for x,y in zip(X,V.get((e,f),Z)))
   if f in (a,b):break
   z+= (next(iter(A[f]-{e})),)
  P.append((z,X))
 if any(z[-1]!=b for z,_ in P)or sorted(len(z)-1 for z,_ in P)!=[2,3,3]:continue
 P.sort(key=lambda x:(len(x[0]),x[0]))
 B=P[0][1]
 u,v=tuple(tuple(a-b for a,b in zip(X,B))for _,X in P[1:])
 Theta.add((u,v))
assert len(Theta)==30
def dot(u,v):return sum(a*b for a,b in zip(u,v))%p
def rk(R):
 B=[]
 for r in R:
  r=list(x%p for x in r)
  for j,u in B:r=[(x-r[j]*y)%p for x,y in zip(r,u)]
  h=next((i for i,x in enumerate(r)if x),None)
  if h is not None:
   k=pow(r[h],-1,p);B.append((h,[k*x%p for x in r]))
 return len(B)
if __name__=='__main__':
 hist=Counter();miss=[]
 for i in range(6):
  for a in product(range(p),repeat=5-i):
   beta=(0,)*i+(1,)+a;R=[]
   for u,v in Theta:
    a,b=dot(u,beta),dot(v,beta)
    if a and b and a!=b:R.append(tuple(b*x-a*y for x,y in zip(u,v)))
   d=rk(R);hist[d]+=1
   if d<5:miss.append((beta,d,len(R)))
 assert hist=={5:19473,4:60,3:30,0:45}
 print('30 charts; 19,608 projective directions; 19,473 full-rank')
