from itertools import combinations_with_replacement
def checked(n,qs):
 M3=list(combinations_with_replacement(range(n),3));di={m:i for i,m in enumerate(M3)}
 def times(i,Q):
  z=0
  for j,k in Q:z^=1<<di[tuple(sorted((i,j,k)))]
  return z
 def rank(rows):
  b={}
  for x in rows:
   while x:
    i=x.bit_length()-1
    if i in b:x^=b[i]
    else:b[i]=x;break
  return len(b)
 good=[]
 for l in range(1,1<<n):
  piv=l.bit_length()-1
  vs=[[(j,j)] for j in range(n)]
  A=[[i] if i!=piv else [j for j in range(n) if j!=piv and (l>>j&1)] for i in range(n)]
  Q={}
  for i,j in qs:
   for x in A[i]:
    for y in A[j]:
     z=tuple(sorted((x,y)));Q[z]=1-Q.get(z,0)
  Y=[q for q in Q if Q[q]]
  cub=0
  for i,j in Y:
   if i!=j:cub^=1<<di[(i,i,j)];cub^=1<<di[(i,j,j)]
  L=[times(i,Y) for i in range(n) if i!=piv]
  if rank(L+[cub])==rank(L):good.append(l)
 return good
tests=[(2,[(0,0),(0,1),(1,1)]),(3,[(0,1),(2,2)]),(4,[(0,1),(2,3)]),(4,[(0,0),(0,1),(1,1),(2,3)]),(5,[(0,1),(2,3),(4,4)])]
for n,q in tests:print(n,q,checked(n,q))
