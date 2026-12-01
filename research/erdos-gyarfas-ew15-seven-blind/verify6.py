from pathlib import Path
from itertools import combinations
from score import seed,prior,placements,solve,tie_rank,setup
from reuse import canon
from orderkey import key,visible,lift_order
from maskrank import rank_mask
from weld_strong import query as native
from weld_crossing import query as topological
assert len(seed)==len(set(seed))==457 and len(prior)==len(set(prior))==801
for Q in seed:
 assert canon(Q)==Q and all(2*r<=f and f-2*r!=1 for a,r,f in Q)
 assert native(Q)[0] is False
for Q,O in prior:
 assert set(O)==visible(Q) and key(Q,O)==(Q,O)
 assert all(2*r<=f and f-2*r!=1 for a,r,f in Q)
 assert topological(Q,lift_order(O))[0] is False
print('keys',len(seed),len(prior),flush=True)
G=tuple(map(int,Path('breaks.txt').read_text().splitlines()[10]));m=G.index(6)
M=frozenset((0,1,2,9,13,14))
assert G==(1,1,1,1,2,1,1,1,5,6,5,1,1,1,2) and m==9
R=tie_rank(G,m)
def norm(T,fn=lambda i:i):
 norm=[]
 for I,W in T:
  Q=tuple(map(fn,I));P=sorted(range(len(Q)),key=lambda j:Q[j])
  norm.append((tuple(Q[j] for j in P),frozenset(tuple(w[j] for j in P) for w in W)))
 return frozenset(norm)
def check(V,X):
 j=V.index(6); K=set(range(15))-X
 S=placements(V,X); F=placements(V,j)
 assert S==tuple({W for W in A if all(i in K for i,v in W)} for A in F)
 T,n,ok=setup(V,X); T0,_,ok0=setup(V,j)
 assert ok and ok0 and T==tuple((I,W) for I,W in T0 if set(I)<=K)
 P=[I for I,W in T if len(I)==2]; Q=[I for I,W in T if len(I)==5]
 assert len(P)==len(set(P))==36 and set(P)==set(combinations(sorted(K),2))
 assert len(Q)==15-n and all(len(set(I))==5 and set(I)<=K for I in Q)
 return S,T,len(Q)
S,T,q=check(G,M)
for label,V,fn in [
 ('original',G,lambda i:i),
 ('rotation',G[1:]+G[:1],lambda i:(i-1)%15),
 ('reflection',G[::-1],lambda i:14-i),
 ('reflected mate',G,lambda i:(18-i)%15)]:
 X=frozenset(map(fn,M)); (A,B),U,_=check(V,X)
 move=lambda C:{tuple(sorted((fn(i),v) for i,v in W)) for W in C}
 assert (A,B)==tuple(map(move,S)) and norm(U)==norm(T,fn)
 rank=[-1]*15
 for i in range(15):rank[fn(i)]=R[i]
 assert tuple(rank)==rank_mask(V,X)[2]
 ans=solve(V,X,A|B,rank=rank)
 assert ans==(0,117,True)
 print(label,''.join(map(str,V)),sorted(X),'pair/quintet',36,q,'clauses',len(A),len(B-A),ans,flush=True)
