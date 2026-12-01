from itertools import product,combinations
from collections import Counter
import json
V=tuple(range(5));E=set(combinations(V,2))
def e(a,b):return tuple(sorted((a,b)))
def edges(C):return [e(i,j) for i,j in zip(C,C[1:]+C[:1])]
def norm(r):
 return min(u[i:]+u[:i] for u in (r,r[::-1]) for i in range(len(r)))
def linkok(c,v,Q,M):
 adj=Counter()
 for f in c:
  for i,x in enumerate(f):
   if x!=v:continue
   adj[e(f[i-1],f[(i+1)%len(f)])]+=1
 if len(Q[v])==2:return len(adj)==1 and set(adj.values())=={2}
 if len(adj)!=len(Q[v]) or any(x!=1 for x in adj.values()):return False
 if Counter(t for p in adj for t in p)!={x:2 for x in Q[v]}:return False
 a={next(iter(adj))[0]}
 while True:
  b=a|{v for ij in adj if a.intersection(ij) for v in ij}
  if b==a:break
  a=b
 return a==Q[v] and (v!=0 or set(adj)==M)
ms=set(edges((1,2,3,4)))
PRE=((0,1,2),(0,3,4))
allf=[]
cross=((1,3),(1,4),(2,3),(2,4))
for omitted in [p for k in range(5) for p in combinations(cross,k)]:

 graph=E-set(omitted)
 Q={v:{x for x in V if e(v,x) in graph} for v in V}
 cap=Counter({x:2 for x in graph});cap.subtract(e for q in PRE for e in edges(q))
 for b in (len(graph)-5+1,len(graph)-5+2):
  slots=2*len(graph)-3*(b-1)
  opts=[]
  for n in range(3,slots+1):
   for C in product(V,repeat=n):
    if C!=norm(C) or any(C[i-1] in (C[i],C[(i+1)%n]) for i in range(n)):continue
    uses=Counter(edges(C))
    if uses-cap:continue
    opts.append((C,uses))
  N=0
  def rec(at,n,rem,faces):
   global N
   if not n:
    if rem:return
    if all(linkok(PRE+tuple(faces),v,Q,ms) for v in V):
     N+=1; allf.append((omitted,b,PRE+tuple(faces)))
    return
   lim=sum(rem.values())-3*(n-1)
   for i in range(at,len(opts)):
    C,h=opts[i]
    if len(C)>lim or h-rem:continue
    rec(i,n-1,rem-h,faces+[C])
  rec(0,b-2,+cap,[])
  print('B2/high',omitted,b,N)
print('total',len(allf));json.dump(allf,open('b2_regions.json','w'))

