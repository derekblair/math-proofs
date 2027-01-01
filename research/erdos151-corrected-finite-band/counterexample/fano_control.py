"""Construct the known Fano flag graph and certify every Wagner link."""
from itertools import combinations,permutations
from pathlib import Path
P=range(1,8)
lines=sorted({tuple(sorted((a,b,a^b)))for a,b in combinations(P,2)})
F=[(p,L)for L in lines for p in L]
N=len(F);assert len(lines)==7 and N==21
A=[[int(p not in M and q not in L)for q,M in F]for p,L in F]
assert all(sum(a)==8 for a in A)
W=lambda i,j:(i-j)%8 in (1,4,7)
iso=[]
for v in range(N):
 nbr=tuple(i for i in range(N)if A[v][i])
 f=next(q for q in permutations(nbr)if all(A[q[i]][q[j]]==W(i,j)for i,j in combinations(range(8),2)))
 iso.append(list(f))
found=[]
for a,b,c,d in permutations(range(N),4):
 if a!=min(a,b,c,d) or b>d:continue
 if not(A[a][b]and A[b][c]and A[c][d]and A[d][a]and not A[a][c] and not A[b][d]):continue
 q=[a,b,c,d];cones=[v for v in range(N)if all(A[v][x]for x in q)]
 if len(cones)>=2:found.append((q,cones))
assert len(found)==42
q,cones=found[0]
print('First cyclic square:',q,'common cones:',cones,'number of double-cone squares:',len(found))
print('Both cones and every Wagner neighborhood verified in Fano flag graph.')
import sys
if len(sys.argv)>1 and sys.argv[1]=='--lean':
 out=[]
 bm=[sum(x<<i for i,x in enumerate(a))for a in A]
 out+=['import Lean','namespace FanoDoubleCone','set_option maxHeartbeats 0',
  'def bm : List Nat := '+str(bm),
  'def linkCerts : List (List Nat) := '+str(iso),
  'def square : List Nat := '+str(q),
  'def u : Nat := '+str(cones[0]),
  'def v : Nat := '+str(cones[1])]
 Path('FanoData.lean').write_text('\n'.join(out)+'\n')
