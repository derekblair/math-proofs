"""Canonicalize complete embeddings under explicit chart/ghost bijections."""
import json,sys
from pathlib import Path
from itertools import permutations
A=json.load(open('local-data.json'))['charts']
R={}
for line in sys.stdin if '--stdin' in sys.argv else open('p21/lp/small-raw.txt'):
 if line.startswith('R '):
  c,h,t,*E=map(int,line.split()[1:])
  R.setdefault(c,set()).add((h,t,*E))
def transfer(Q,p):
 h,t,*E=Q
 out=[0]*12
 for u,A in enumerate(E):
  mask=A
  while mask:
   j=(mask&-mask).bit_length()-1
   out[p[u]]|=1<<p[j]
   mask&=mask-1
 return (p[h],-1 if t<0 else p[t],*out)
for c,S in R.items():
 C=A[str(c)]
 P=[p for p in permutations(range(9)) if all(
     sum(1<<p[v] for v in range(9) if C[u]>>v&1)==C[p[u]] for u in range(9))]
 P=[p+q for p in P for q in permutations(range(9,12))]
 Q=[]
 for s in sorted(S):
  if s in S:
   Q.append(s)
   S.difference_update(transfer(s,p) for p in P)
 Path(f'p21/lp/old-{c}.json').write_text(json.dumps(Q,separators=(',',':')))
 print(c,len(P),len(Q),flush=True)
