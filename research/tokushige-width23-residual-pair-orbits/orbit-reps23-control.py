from itertools import permutations,product
from pathlib import Path
from collections import defaultdict
from random import Random
R=Random(20261205);G=[(p,v) for p in permutations(range(3)) for v in product(range(3),repeat=3)]
def apply(x,p,v):
 d=(x%3,(x//3)%3,x//9)
 return sum(((d[p[j]]+v[j])%3)*3**j for j in range(3))
def word(W,p,v):return tuple(sorted(apply(x,p,v) for x in W))
def direct(A,B):return min((word(A,p,v),word(B,p,v)) for p,v in G)
def staged(A,B):
 X=[(word(A,p,v),p,v) for p,v in G];m=min(t[0] for t in X)
 return m,min(word(B,p,v) for q,p,v in X if q==m)
D={n:(Path("atlas")/f"ATLAS{n}.bin").read_bytes() for n in range(7,11)}
L=Path("REP-ORBITS-PENDING23.roster").read_text().splitlines()
rows=defaultdict(list)
for line in L:
 w,p,i,j=line.split(); rows[w].append((int(i),int(j),p))
count=0
for w,vals in sorted(rows.items()):
 a,b=map(int,w.split('x'))
 for i,j,path in R.sample(vals,min(48,len(vals))):
  assert f"{i} {j}" in Path(path).read_text().splitlines()[1:]
  A=D[a][a*i:a*(i+1)]
  B=word(D[b][b*(j//27):b*(j//27+1)],(0,1,2),(j%3,(j//3)%3,(j//9)%3))
  z=direct(A,B);assert z==staged(A,B)
  for p,v in R.sample(G,6):assert z==direct(word(A,p,v),word(B,p,v))
  count+=1
print('checked literal representatives',count,'and transformed pairs',6*count)
