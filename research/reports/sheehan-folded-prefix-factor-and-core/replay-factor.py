from collections import Counter
from itertools import permutations,product
def literal(p):
 n=len(p);z=Counter()
 if n==1:return Counter({(0,0):1})
 # Exhaust edge subset via degree branching (no forced-rung-to-cut lemma).
 E=[(i,i+1)for i in range(n-1)]+[(n+i,n+i+1)for i in range(n-1)]+[(i,n+p[i])for i in range(n)]
 targets=[1 if i%n in [0,n-1] else 2 for i in range(n*2)]
 rem=Counter(u for e in E for u in e); G=[[] for i in targets]
 def rec(j,k):
  if j==len(E):
   v=0;prev=-1;seen={0}
   while True:
    nbr=[u for u in G[v] if u!=prev]
    if not nbr:break
    prev,v=v,nbr[0];seen.add(v)
   if v not in [n-1,2*n-1]:return
   u=n
   while u not in seen:
    seen.add(u)
    nbr=[w for w in G[u] if w not in seen]
    if not nbr:break
    u=nbr[0]
   if len(seen)==2*n:z[(k,int(v==2*n-1))]+=1
   return
  a,b=E[j];rem[a]-=1;rem[b]-=1
  if targets[a]<=rem[a] and targets[b]<=rem[b]:rec(j+1,k)
  if targets[a]>0 and targets[b]>0:
   G[a].append(b);G[b].append(a);targets[a]-=1;targets[b]-=1
   rec(j+1,k+int(j>=2*n-2))
   G[a].pop();G[b].pop();targets[a]+=1;targets[b]+=1
  rem[a]+=1;rem[b]+=1
 rec(0,0);return z
def factor(x,y):
 z=Counter()
 for (i,t),a in x.items():
  for (j,s),b in y.items():z[(i+j,t^s)]+=a*b
 return z
blocks={n:[(p,literal(p)) for p in permutations(range(n))] for n in range(1,5)}
cnt=0
for a,b in product(blocks,repeat=2):
 for (p,P),(q,Q) in product(blocks[a],blocks[b]):
  assert literal(p+tuple(a+j for j in q))==factor(P,Q)
  cnt+=1
print('exact two-block degree-subset cases',cnt)
cnt=0
for n in range(2,8):
 p=tuple(reversed(range(n)))
 assert literal(p)==Counter({(0,0):1,(2,1):n-1})
for t in range(1,5):
 for q in permutations(range(t)):
  p=tuple(2*q[i//2]+i%2 for i in range(2*t))
  L=literal(p);assert not any(s for k,s in L)
  assert (L[(4,0)]>0)==(q!=tuple(range(t)))
  cnt+=1
print('reversals 6 and synchronized degree-subset cases',cnt)
