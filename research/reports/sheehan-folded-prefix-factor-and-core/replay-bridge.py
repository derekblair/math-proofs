from itertools import product
cnt=0
for x,a,g,b,t in product(range(4),range(1,9),range(1,9),range(1,9),range(4)):
 u=x+2*a;y=u+2*g;v=y+2*b;n=v+1+t
 p=list(range(n))
 for i,j in ((x,u),(y,v),(u-1,y+1)):p[i],p[j]=p[j],p[i]
 S=set(range(x,u))|set(range(y+1,v+1));T={p[i]for i in S}
 G=[[]for _ in range(2*n)]
 def add(u,v):G[u].append(v);G[v].append(u)
 for o,A in ((0,S),(n,T)):
  L=sorted(A)
  for i,j in zip(L[::2],L[1::2]):assert j==i+1
  for i in range(n-1):
   if i not in set(L[::2]):add(o+i,o+i+1)
 for i in S:add(i,n+p[i])
 assert all(len(L)==(1 if i%n in (0,n-1) else 2) for i,L in enumerate(G))
 seen=set()
 for q,t0 in [(0,n-1),(n,2*n-1)]:
  while q not in seen:
   seen.add(q)
   L=[w for w in G[q]if w not in seen]
   if not L:break
   assert len(L)==1
   q=L[0]
  assert q==t0
 assert len(seen)==2*n
 assert all(any(p[i]>c for i in range(x,c+1))for c in range(x,v))
 cnt+=1
print('explicit bridged-interval fixtures',cnt)
