from pathlib import Path
adj=tuple(map(int,Path(__file__).with_name('rows.txt').read_text().split()))
n=len(adj); full=(1<<n)-1
for u,a in enumerate(adj):
 assert not a>>u&1 and all((a>>v&1)==(b>>u&1) and (not (a>>v&1) or not a&b) for v,b in enumerate(adj))
def sets(P,k,S=0):
 if not k:
  yield S; return
 while P.bit_count()>=k:
  x=P&-P; P^=x
  yield from sets(P&~adj[x.bit_length()-1],k-1,S|x)
M=list(sets(full,11)); assert not any(sets(full,12))
print(len(M),flush=True)

from itertools import combinations
def solve(P,R,S=0):
 if not R:
  yield from complete(P,S)
  return
 B=min((Q&P for Q in R),key=int.bit_count)
 while B:
  x=B&-B; B^=x; P^=x
  yield from solve(P&~adj[x.bit_length()-1],[Q for Q in R if not Q&x],S|x)
def complete(P,S):
 yield S
 while P:
  x=P&-P; P^=x
  yield from complete(P&~adj[x.bit_length()-1],S|x)
for u in range(n):
 a=1<<u; V=full^a
 N=list(solve(V,[Q for Q in M if not Q&a]))
 print(u,len(N),flush=True)
 T=list(sets(V,10))
 for i,A in enumerate(N):
  for B in N[i:]:
   if not A&B or all(Q&(A|B) for Q in T):
    print('FOUND',u,A,B,not A&B);raise SystemExit
