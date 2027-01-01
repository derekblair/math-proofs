from itertools import permutations,combinations
from pathlib import Path
from rooted import W,relation,SQ
def want(x):
 edges=[]
 for i,j in combinations(range(8),2):
  r,s=x[i],x[j]
  if isinstance(r,int) and isinstance(s,int):z=int(W[r]>>s&1)
  elif isinstance(r,int):z=int(s[0]>>r&1)
  elif isinstance(s,int):z=int(r[0]>>s&1)
  else:
   c=r[0]&s[0]
   if not c:continue
   u=(c&-c).bit_length()-1;z=int(relation(r[0],s[0],u))
  edges.append((i,j,z))
 return edges
patterns=[]
for P in permutations(range(8),4):
 if not all((W[P[i]]>>P[j]&1) == ((i-j)%4!=2)for i,j in combinations(range(4),2)):continue
 for Q in permutations([x for x in range(8)if x not in P]):
  V=P+Q
  patterns.append(tuple(W[V[i]]>>V[j]&1 for i,j in combinations(range(8),2)))
places={ij:i for i,ij in enumerate(combinations(range(8),2))}
solutions=[]
for l in Path('root-types.txt').read_text().splitlines():
 A=list(map(int,l.split()))
 adj=[B for B in A if B!=SQ and (m:=B&SQ) and relation(B,SQ,(m&-m).bit_length()-1)]
 q=[i for i in range(8)if SQ>>i&1]
 if len(adj)!=4:continue
 E=want(q+[(b,)for b in adj])
 if any(all(p[places[i,j]]==z for i,j,z in E)for p in patterns):
  solutions.append(A)
print('square-link extensions',len(solutions))
Path('closed-square-types.txt').write_text(''.join(' '.join(map(str,x))+'\n' for x in solutions))
