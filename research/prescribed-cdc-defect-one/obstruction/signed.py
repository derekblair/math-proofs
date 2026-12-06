from scout import *
E=[(13,14),(13,20),(13,2),(0,18),(3,16),(14,23),(4,15),(14,19),(5,21),(15,17),(6,17),(15,18),(7,18),(16,19),(8,22),(1,20),(9,20),(16,21),(10,21),(19,22),(11,22),(17,23),(12,23)]
S=[[8,6,3],[4,10,5],[2,7,12],[0,9,11,1]]

def signed(E,S):
 n=sum(map(len,S));touch=[(u,v)for c in S for u,v in zip(c,c[1:]+c[:1])]
 cuts=edge_splits(E,n); trials=0
 for p in orderings(E,n):
  st=dict(zip(p,range(n))); prev={v:(st[v]-1)%n for v in p}
  ss=[tuple(i for i,(u,v)in enumerate(zip(p,p[1:]+p[:1]))if ((c>>u)^(c>>v))&1)for c in cuts]
  for signs in range(1<<n):
   trials+=1
   parents=list(range(n))
   def f(v):
    while parents[v]!=v:
     v=parents[v]
    return v
   for a,b in touch:
    u=st[a] if signs>>a&1 else prev[a]
    v=prev[b] if signs>>b&1 else st[b]
    u=f(u);v=f(v)
    if u!=v:parents[u]=v
   if all(f(u)!=f(v)for u,v in ss):return p,signs,trials
 return None

def materialize(E,S,p,signs):
 n=len(p); A=[[]for _ in range(2*n-2)]
 for u,v in E:A[u].append(v);A[v].append(u)
 def path(a,b):
  P={a:None}; Q=[a]
  for u in Q:
   if u==b:break
   for v in A[u]:
    if v not in P:P[v]=u;Q.append(v)
  Z=[b]
  while Z[-1]!=a:Z.append(P[Z[-1]])
  return Z[::-1]
 paths=[path(a,b) for a,b in zip(p,p[1:]+p[:1])]
 nbs={}
 for c in S:
  for a,b in zip(c,c[1:]+c[:1]):
   if not (signs>>a&1):ka=next(i for i,z in enumerate(paths)if z[-1]==a)
   else:ka=next(i for i,z in enumerate(paths)if z[0]==a)
   if signs>>b&1:kb=next(i for i,z in enumerate(paths)if z[-1]==b)
   else:kb=next(i for i,z in enumerate(paths)if z[0]==b)
   nbs[a,ka]=b,kb;nbs[b,kb]=a,ka
 rem=set(range(n)); C=[list(c)for c in S]
 while rem:
  i=min(rem); a=paths[i][0]; start=a
  z=[]
  while i in rem:
   x=paths[i] if a==paths[i][0] else paths[i][::-1]
   assert x[0]==a
   rem.remove(i);z.extend(x)
   a,i=nbs[x[-1],i]
  assert a==start and len(z)==len(set(z));C.append(z)
 from collections import Counter
 expect={tuple(sorted(e)):2 for e in E+[tuple(sorted((a,b)))for c in S for a,b in zip(c,c[1:]+c[:1])]}
 got=Counter(tuple(sorted((a,b)))for c in C for a,b in zip(c,c[1:]+c[:1]))
 assert got==expect
 return C
if __name__=='__main__':
 assert all(any(0<sum(c>>u&1 for u in cyc)<len(cyc) for cyc in S)for c in edge_splits(E,13))
 assert check(E,S,True)==(1024,16)
 print('orientable candidates',check(E,S,True))
 t=signed(E,S);print('signed choice',t,flush=True)
 print('literal cover',materialize(E,S,*t[:2]),flush=True)
