from pathlib import Path
from itertools import combinations
from score import placements,solve,tie_rank,setup
from orderkey import ring
P=Path('breaks.txt').read_text().splitlines()
def check(G,M):
 A,B=placements(G,M);T,n,ok=setup(G,M)
 assert ok
 R=set(range(15))-M
 for c in A|B:
  assert len({i for i,_ in c})==len(c) and all(i in R for i,_ in c)
 I=[i for i,_ in T if len(i)==2]
 assert set(I)==set(combinations(sorted(R),2)) and len(I)==len(set(I))==78
 J=[i for i,_ in T if len(i)==5]
 assert len(J)==15-n and all(len(set(i))==5 and set(i)<=R for i in J)
 return A,B,len(J)
for k,ss in ((10,(0,1,2,13,14)),(88,(2,))):
 G=tuple(map(int,P[k]));m=G.index(6);R=tie_rank(G,m)
 for s in ss:
  M=frozenset({m,s});a,b,q=check(G,M);print('raw mask',k,m,s,'pair/quintet',78,q,flush=True)
  for label,V,fn in [('rotation',G[1:]+G[:1],lambda i:(i-1)%15),
                     ('reflection',G[::-1],lambda i:14-i)]:
   N=frozenset(map(fn,M));c,d,w=check(V,N)
   move=lambda A:{tuple(sorted((fn(i),l) for i,l in z)) for z in A}
   assert (c,d,w)==(move(a),move(b),q)
   rank=[-1]*15
   for i in range(15):rank[fn(i)]=R[i]
   result=solve(V,N,c|d,rank=rank)
   assert result[0]==0 and result[2]
   print(label,k,sorted(N),w,result,flush=True)
