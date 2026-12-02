from pathlib import Path
from score import seed,prior,placements,solve,tie_rank
from reuse import canon
from orderkey import key,visible,lift_order
from weld_strong import query as native
from weld_crossing import query as topological
assert len(seed)==len(set(seed))==457 and len(prior)==len(set(prior))==725
for Q in seed:
 assert canon(Q)==Q and all(2*r<=f and f-2*r!=1 for a,r,f in Q)
 assert native(Q)[0] is False
for Q,O in prior:
 assert set(O)==visible(Q) and key(Q,O)==(Q,O)
 assert all(2*r<=f and f-2*r!=1 for a,r,f in Q)
 assert topological(Q,lift_order(O))[0] is False
print('keys',len(seed),len(prior),flush=True)
patterns=Path('breaks.txt').read_text().splitlines()
for k,sm in [(10,(0,1,2,13,14)),(88,(2,))]:
 G=tuple(map(int,patterns[k]));m=G.index(6)
 rank=tie_rank(G,m)
 mir=lambda i:(2*m-i)%15
 tested={}
 for s in sm:
  M=frozenset((m,s));N=placements(G,M)
  ans=solve(G,M,N[0]|N[1],rank=rank)
  assert ans[0]==0 and ans[2]
  tested[s]=N,ans
  print(k,m,s,len(N[0]),len(N[1]-N[0]),ans,flush=True)
 if k==10:
  assert all(G[i]==G[mir(i)] for i in range(15))
  for s in sm:
   r=mir(s)
   if r in tested:continue
   M=frozenset((m,r));N=placements(G,M)
   rename=lambda A:{tuple(sorted((mir(i),v) for i,v in W)) for W in A}
   assert N==tuple(map(rename,tested[s][0]))
   ans=solve(G,M,N[0]|N[1],rank=tuple(rank[mir(i)] for i in range(15)))
   assert ans==tested[s][1]
   print(k,m,r,len(N[0]),len(N[1]-N[0]),ans,'reflected from',s,flush=True)
