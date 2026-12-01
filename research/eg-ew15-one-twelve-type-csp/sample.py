from pathlib import Path
from collections import defaultdict
from csp import setup,test
D=defaultdict(list)
for ln in Path('REPLAY.log').read_text().splitlines():
 k,g,m,r,s,n,c,u,w=ln.split()
 if s=='survives':D[int(r)].append((int(u),int(k),int(m),g))
for r,dat in sorted(D.items()):
 R=sorted(dat)
 for j in sorted({0,len(R)//2,len(R)-1}):
  u,k,m,g=R[j];G=tuple(map(int,g))
  T,why=setup(G);assert not why
  z,n,c,cap,F=test(G,T,m,64)
  assert z=='survives' and cap==u and all(tuple(F[i] for i in J) in A for J,A in T)
  print(r,k,m,'found',c,'nodes',n,'product',u,flush=True)
