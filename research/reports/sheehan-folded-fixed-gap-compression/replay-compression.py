from itertools import product
from collections import Counter
import random

def local(g):
 n=2*g; E=[(i,i+1) for i in range(g-1)]+[(g+i,g+i+1) for i in range(g-1)]+[(i,g+i) for i in range(g)]+[(0,n),(g,n+1),(g-1,n+2),(2*g-1,n+3)]
 G=[[]for _ in range(n+4)]; rem=Counter(u for e in E for u in e); D=[2]*n+[1]*4; L=Counter()
 def rec(j,h):
  if j==len(E):
   used={i for i in range(n,n+4)if G[i]}; P=[];seen=set()
   while used:
    s=min(used);x=s
    while x not in seen:
     seen.add(x);ns=[y for y in G[x] if y not in seen]
     if not ns:break
     x=ns[0]
    if x not in used or x==s:return
    P.append((s-n,x-n));used-={s,x}
   if len(seen)==n+2*len(P):L[(tuple(P),h)]+=1
   return
  a,b=E[j];rem[a]-=1;rem[b]-=1
  if all(u>=n or D[u]<=rem[u]for u in (a,b)):rec(j+1,h)
  if D[a] and D[b]:
   D[a]-=1;D[b]-=1;G[a].append(b);G[b].append(a)
   rec(j+1,h+int(2*g-2<=j<3*g-2))
   G[a].pop();G[b].pop();D[a]+=1;D[b]+=1
  rem[a]+=1;rem[b]+=1
 rec(0,0)
 W=Counter({(((0,2),(1,3)),0):1,(((0,1),),1):1,(((2,3),),1):1})
 for i in range(2):W[(((i,2+(i^(g%2))),),g)]=1
 if g>1:W[(((0,1),(2,3)),2)]=g-1
 assert L==W,(g,L,W)

def score(p):
 n=len(p); out=set()
 if n<=1:return {(0,0)}
 moved={i for i in range(n)if p[i]!=i};idx={v:i for i,v in enumerate(sorted(moved))}
 def rec(i,S,A):
  if i>=n:
   T=sorted(p[x]for x in S)
   if any(b!=a+1 for a,b in zip(T[::2],T[1::2])):return
   D=set(T[::2]); G=[[]for _ in range(2*n)]
   def add(a,b):G[a].append(b);G[b].append(a)
   for o,C in ((0,A),(n,D)):
    for j in range(n-1):
     if j not in C:add(o+j,o+j+1)
   for j in S:add(j,n+p[j])
   seen=set()
   def walk(j):
    while j not in seen:
     seen.add(j);ns=[v for v in G[j] if v not in seen]
     if not ns:return j
     j=ns[0]
   a,b=walk(0),walk(n)
   if len(seen)==2*n and {a,b}=={n-1,2*n-1}:out.add((sum(1<<idx[v]for v in S&moved),int(a==2*n-1)))
   return
  rec(i+1,S,A)
  if i+1<n:rec(i+2,S|{i,i+1},A|{i})
 rec(0,set(),set())
 return out
def comp(p):
 L=[i for i,x in enumerate(p)if i!=x]
 if not L:return [0]
 h={L[0]:0}
 for a,b in zip(L,L[1:]):
  g=b-a-1;h[b]=h[a]+1+(g if g<=1 else 2+g%2)
 q=list(range(h[L[-1]]+1))
 for i in L:q[h[i]]=h[p[i]]
 assert len(q)<=4*len(L)-3
 assert all((h[i]-i)%2==(h[L[0]]-L[0])%2 for i in L)
 return q

for g in range(1,13):local(g)
print('verified exact independent degree-subset strip weights, g=1..12')
rng=random.Random(204843); count=Counter()
for n in range(4,17):
 for mode in range(3):
  for _ in range(75):
   p=list(range(n)); L=rng.sample(range(n),rng.randint(2,n))
   parts=[L] if mode!=1 else [[i for i in L if i%2==e]for e in (0,1)]
   for U in parts:
    if mode<2:
     for a,b in zip(U[::2],U[1::2]):p[a],p[b]=p[b],p[a]
    else:
     V=U[:];rng.shuffle(V)
     for a,b in zip(U,V):p[a]=b
   q=comp(p)
   assert score(p)==score(q),(p,q)
   count[(mode,len(q)<len(p))]+=1
print('exact full moved-mask/pairing support replay by mode and did-shrink',sorted(count.items()))
