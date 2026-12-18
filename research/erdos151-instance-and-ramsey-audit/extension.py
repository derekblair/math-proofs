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
def solve(P,R):
 if not R:return 0
 B=min((Q&P for Q in R),key=int.bit_count)
 while B:
  x=B&-B; B^=x; P^=x
  V=solve(P&~adj[x.bit_length()-1],[Q for Q in R if not Q&x])
  if V is not None:return V|x
 return None
print(solve(full,M))
