from functools import cache
#!/usr/bin/env python3
"""Literal exact rooted-load/geometry replay for five physical deletions."""
from functools import cache
from itertools import product
L=(0,2,1,3);R=(0,3,1,2)
def join(A,B):
 return frozenset(tuple(L[x]^R[y] for x,y in zip(a,b)) for a,b in product(A,B))|frozenset(
     tuple(R[x]^L[y] for x,y in zip(a,b)) for a,b in product(A,B))
G={};tag={}
def new(c=None):
 v=max(G,default=-1)+1;G[v]=set()
 if c is not None:tag[v]=c
 return v
def edge(x,y):G[x].add(y);G[y].add(x)
def add_tree(t,sites):
 if isinstance(t,int):v=new(t)
 else:
  v=new();a,b=[add_tree(u,sites) for u in t];edge(v,a);edge(v,b)
 sites.add(v);return v
def add_path(a,b,cs):
 p=[a]
 for c in cs:
  v=new();w=new(c);edge(v,w);p.append(v)
 p.append(b)
 for x,y in zip(p,p[1:]):edge(x,y)
 return p
a,b=new(),new()
tails=[];roots=[]
for k in range(4):
 Q=set();ls=[(i+k)%6 for i in range(6)]
 roots.append(add_tree(( ((ls[0],ls[1]),ls[2]), (ls[3],(ls[4],ls[5])) ),Q));tails.append(Q)
paths=[add_path(a,b,[4]*8)]
for k in range(4):
 paths.append(add_path(a if k<2 else b,roots[k],[k]*6))
@cache
def supp(u,v):
 if u in tag:return 1<<tag[u]
 s=0
 for w in G[u]-{v}:s|=supp(w,u)
 return s
@cache
def P(u,v):
 if u in tag:return frozenset([tuple(int(tag[u]==i) for i in range(6))])
 A,B=[P(w,u) for w in sorted(G[u]-{v})]
 return join(A,B)
def checkcore():
 assert set().union(*tails)<=set(G)
 assert len(set().union(*tails))==sum(map(len,tails))
 for S in tails:
  assert {tag[v] for v in S if v in tag}==set(range(6))
 I={(v,w) for v in G for w in G[v] if supp(v,w)==63 and supp(w,v)==63}
 assert {v for v in G if sum((v,w) in I for w in G[v])==3}=={a,b}
 for path in paths:
  assert all((u,v) in I for u,v in zip(path,path[1:]))
def delete(v,prev,nxt):
 [w]=G[v]-{prev,nxt};assert w in tag and len(G[w])==1
 del tag[w];del G[w];del G[v]
 G[prev].remove(v);G[nxt].remove(v);edge(prev,nxt)
 P.cache_clear();supp.cache_clear()
checkcore();steps=0
for idx,path in enumerate(paths):
 middle=(len(path)-1)//2
 A=path[:middle+1];B=path[middle+1:];pivot=(A[-1],B[0])
 before=(P(*pivot),P(*pivot[::-1]))
 for direction in [0,1]:
  ys,other=(A,B) if direction==0 else (B[::-1],A[::-1])
  k=1
  while k<len(ys):
   u,v=ys[k-1:k+1]
   w=ys[k+1] if k+1<len(ys) else other[0]
   left,right=P(u,v),P(v,w)
   assert len(right)>=len(left)
   if len(right)!=len(left):
    k+=1
    continue
   assert left==right
   delete(v,u,w);ys.pop(k);steps+=1
   if direction==0:A,B=ys,other
   else:A,B=other[::-1],ys[::-1]
   paths[idx]=A+B
   pivot=(A[-1],B[0])
   assert (P(*pivot),P(*pivot[::-1]))==before
   checkcore()
assert steps>0
print('physical 4-tail fixture:',steps,'mono plateau sites removed; both literal cut-load sets and all five core paths checked at each deletion')
