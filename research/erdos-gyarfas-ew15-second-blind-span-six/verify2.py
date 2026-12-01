from pathlib import Path
import sys
from score import seed,prior,read,placements,solve,DOM,TYPES
from reuse import canon
from orderkey import key,visible,lift_order
from weld_strong import query as native
from weld_crossing import query as topological
k,m=map(int,sys.argv[1:3])
G=tuple(map(int,Path('breaks.txt').read_text().splitlines()[k]));assert G.count(6)==1 and G[m]==6
new=read(sys.argv[3]);assert len(set(new))==len(new) and not(set(new)&set(prior))
assert len(seed)==len(set(seed))==457 and len(prior)==len(set(prior))==185
for Q in seed:
 assert canon(Q)==Q and all(2*r<=f and f-2*r!=1 for a,r,f in Q)
 assert native(Q)[0] is False
for Q,O in prior+new:
 assert set(O)==visible(Q) and key(Q,O)==(Q,O)
 assert all(2*r<=f and f-2*r!=1 for a,r,f in Q)
 assert topological(Q,lift_order(O))[0] is False
def check(G,m):
 A,B=placements(G,m)
 _,C=placements(G,m,learned=new)
 s=solve(G,m,A|B|C)
 print(''.join(map(str,G)),m,len(A),len(B-A),len(C-A-B),s,flush=True)
 assert s[0]==0 and s[2]
 return A,B,C
print('keys',len(seed),len(prior),len(new),flush=True)
S=check(G,m)
def rename(N,fn):return {tuple(sorted((fn(i),v) for i,v in W)) for W in N}
for V,j,fn in [(G[1:]+G[:1],(m-1)%15,lambda i:(i-1)%15),(G[::-1],14-m,lambda i:14-i)]:
 assert check(V,j)==tuple(rename(N,fn) for N in S)
