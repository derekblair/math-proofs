from itertools import product
from functools import lru_cache
def trees(k):
    G=[((0,k),(1,k),(2,k))]
    for j in range(3,k):
      p=k+j-2
      G=[E[:i]+((a,p),(b,p),(j,p))+E[i+1:] for E in G for i,(a,b) in enumerate(E)]
    return G
def splits(E,k):
 adj=[[] for _ in range(2*k-2)]
 for x,y in E:adj[x].append(y);adj[y].append(x)
 S=[]
 def visit(x,y):
  m=1<<x if x<k else 0
  for z in adj[x]:
   if z!=y:m|=visit(z,x)
  if x>=k and y>=k:S.append(m)
  return m
 visit(0,-1)
 return S
def bad(k):
 M=(1<<k)-1;B=[]
 for x in product(range(1,4),repeat=k-1):
  X=(1,*x);p=0;K=1
  for y in X:p^=y;K|=1<<p
  if p or K!=15:continue
  Z=bytearray(1<<k)
  safe=0
  for j in range(1,1<<k):
   i=(j&-j).bit_length()-1;Z[j]=X[i]^Z[j&(j-1)]
   if not Z[j]:safe|=1<<j
  B.append(safe)
 return B
if __name__=='__main__':
  for k in range(3,9):
   B=bad(k)
   ctr=0;winner=None
   for E in trees(k):
    T=sum(1<<a for a in splits(E,k))
    ctr+=1
    if all(T&N for N in B):
     winner=E;break
   print(k,len(B),ctr,winner,flush=True)
