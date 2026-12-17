from itertools import combinations,product
from functools import lru_cache

def graph(a,b,mask):
 n=a+b; adj=[0]*n
 for i in range(a):
  for j in range(b):
   if mask>>(i*b+j)&1:
    adj[i]|=1<<(a+j);adj[a+j]|=1<<i
 return tuple(adj)
def connected(adj):
 c=1;p=0
 while c!=p:
  p=c
  for i,m in enumerate(adj):
   if c>>i&1:c|=m
 return c==(1<<len(adj))-1
def zmax(adj,k):
 n=len(adj); closed=tuple(m|(1<<v) for v,m in enumerate(adj))
 @lru_cache(None)
 def f(S):
  return max([0]+[1+f(S|1<<u) for u in range(n) if not S>>u&1 and any(adj[u]>>w&1 and (S&closed[w]).bit_count()<k for w in range(n))])
 return f(0)
def force(adj,k,S):
 N=(1<<len(adj))-1
 while True:
  new=S
  for v,m in enumerate(adj):
   if S>>v&1 and (m&~S).bit_count()<=k:new|=m
  if new==S:return S==N
  S=new
def fmin(adj,k):
 n=len(adj)
 for size in range(1,n+1):
  if any(force(adj,k,sum(1<<v for v in seed)) for seed in combinations(range(n),size)):return size
 return 0
E={(0,4),(0,5),(0,6),(0,7),(1,3),(1,5),(1,6),(1,7),(2,3),(2,4)}
A=graph(3,5,sum(1<<(u*5+v-3) for u,v in E))
assert (zmax(A,2),fmin(A,2))==(7,2)
seq=(6,5,4,3,2,1,0);wit=(0,0,2,2,3,7,7);S=0;counts=[]
for u,w in zip(seq,wit):
 assert A[u]>>w&1 and not S>>u&1
 c=(S&(A[w]|1<<w)).bit_count();assert c<2;counts.append(c);S|=1<<u
assert not any(force(A,2,1<<v) for v in range(8))
assert force(A,2,(1<<2)|(1<<5))
print('fixture PASS, counts',counts,flush=True)
total=0;hits=[]
for n in range(4,9):
 cnt=0;hit=0
 for a in range(2,n//2+1):
  b=n-a
  for mask in range(1<<(a*b)):
   adj=graph(a,b,mask);d=min(x.bit_count() for x in adj)
   if d<2 or not connected(adj):continue
   for k in range(2,d+1):
    z=zmax(adj,k);f=fmin(adj,k);cnt+=1
    assert z>=n-f
    if z>n-f:
     assert n>=8,(n,a,mask,k,z,f)
     hit+=1
 print(n,cnt,hit,flush=True);total+=cnt;hits.append(hit)
print('PASS total',total,'counterexamples by order',hits,flush=True)
