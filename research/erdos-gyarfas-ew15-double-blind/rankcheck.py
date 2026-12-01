from pathlib import Path
from score import placements,solve,tie_rank
patterns=Path('breaks.txt').read_text().splitlines()
groups={}
for k,l in enumerate(patterns):
 if l.count('6')!=1:continue
 G=tuple(map(int,l));m=G.index(6)
 R=tie_rank(G,m)
 assert R==tuple(range(15))
 canonical=lambda V:tuple(V[i] for i in sorted(range(15),key=lambda j:tie_rank(V,V.index(6))[j]))
 for d in (1,-1):
  for o in range(15):
   V=tuple(G[(o+d*i)%15] for i in range(15))
   assert canonical(V)==G
   if len({tuple(G[(a+b*i)%15] for i in range(15)) for a in range(15) for b in (1,-1)})==30:
    assert tie_rank(V,V.index(6))==tuple(R[(o+d*i)%15] for i in range(15))
    label='asymmetric'
   else:label='symmetric'
 groups[label]=groups.get(label,0)+1
print('dihedral gap-rank orbit audit',groups,flush=True)
G=tuple(map(int,patterns[3]));m=G.index(6)
A,B=placements(G,m)
for V,j,fn in [(G,m,lambda i:i),(G[1:]+G[:1],m-1,lambda i:(i-1)%15),
              (G[::-1],14-m,lambda i:14-i)]:
 a,b=placements(V,j)
 rename=lambda N:{tuple(sorted((fn(i),v) for i,v in W)) for W in N}
 assert (a,b)==(rename(A),rename(B))
 ans=solve(V,j,a|b)
 assert ans==(0,1086,True)
 print('ranked #3',''.join(map(str,V)),j,ans,flush=True)
