from itertools import product
def inv2(n,P):
 p=list(range(n))
 for a,b in P:p[a],p[b]=b,a
 return p
def literal(p,S):
 n=len(p);G=[[]for _ in range(2*n)]
 def add(a,b):G[a].append(b);G[b].append(a)
 for o,T in ((0,S),(n,{p[i] for i in S})):
  L=sorted(T);D=set(L[::2])
  for a,b in zip(L[::2],L[1::2]):assert b==a+1
  for i in range(n-1):
   if i not in D:add(o+i,o+i+1)
 for i in S:add(i,n+p[i])
 assert all(len(L)==(1 if i%n in (0,n-1) else 2) for i,L in enumerate(G))
 seen=set()
 def walk(j):
  while j not in seen:
   seen.add(j);N=[i for i in G[j] if i not in seen]
   if not N:return j
   assert len(N)==1
   j=N[0]
 a,b=walk(0),walk(n)
 assert len(seen)==2*n and {a,b}=={n-1,2*n-1}
 return a==2*n-1
cnt=[[0,0] for _ in range(3)]
for c,u,v,w,t in product(range(3),range(1,12),range(1,12),range(1,12),range(3)):
 x,d,y=c+u,c+u+v,c+u+v+w;n=y+t+1
 if (d-c)%2 or (y-x)%2:continue
 p=inv2(n,[(c,d),(x,y)])
 if c+1<x:
  S={c,c+1}|set(range(x,y));k=0
 elif d+1<y:
  S={y,y-1}|set(range(c+1,d+1));k=1
 else:
  S={c,x,d,y};k=2
 paired=literal(p,S)
 cnt[k][int(paired)]+=1
print('crossing cases split',cnt)
