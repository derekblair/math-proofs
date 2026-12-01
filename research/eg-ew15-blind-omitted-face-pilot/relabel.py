from pathlib import Path
from blind import run
B=Path('breaks.txt').read_text().splitlines()
for k,m in [(195,7),(195,3),(195,10),(153,14)]:
 G=tuple(map(int,B[k]))
 for word,H,s in [('rotate',G[1:]+G[:1],(m-1)%15),('reflect',G[::-1],14-m)]:
  F,n,T=run(H,s)
  assert F is None
  print(k,m,word,n,T['nodes'],T['quotients'],T['learned'],flush=True)
