"""All 9-point resolvable STSs; no appeal to a canonical affine presentation."""
from itertools import combinations
P=set(combinations(range(9),2)); ids={v:i for i,v in enumerate(sorted(P))}
T=[tuple(t)for t in combinations(range(9),3)]
W={sum(1<<i for i in t):sum(1<<ids[u]for u in combinations(t,2))for t in T}
row=[[b for b,m in W.items()if m>>i&1]for i in range(36)]
def cover(M,T):
 if M==0:
  yield tuple(sorted(T));return
 i=(M&-M).bit_length()-1
 for b in row[i]:
  if M&W[b]==W[b]:yield from cover(M^W[b],T+[b])
N=list(cover((1<<36)-1,[]));assert len(N)==len(set(N))==840
nets=[]
for S in N:
 C={tuple(sorted((a,b,c)))for a,b,c in combinations(S,3)if not(a&b or a&c or b&c)}
 assert len(C)==4 and len(set(t for r in C for t in r))==12
 for c in sorted(C):nets.append(set(S)-set(c))
assert len(nets)==len({frozenset(t)for t in nets})==3360
with open('netfilter.txt','w') as f:
 for x in range(512):
  row=sum(1<<j for j,l in enumerate(nets)if x in l)
  print(*(row>>(i*64)&((1<<64)-1) for i in range(53)),file=f)
