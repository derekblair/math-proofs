from itertools import combinations
from functools import lru_cache
from pathlib import Path
import sys
for k in map(int,sys.argv[1:]):
 n=2*k
 path=Path(f'c8supportUnique{k}.data')
 out=Path(f'c8supportInside{k}.data')
 count=0
 with out.open('w') as dst:
  for line in path.open():
   l,r=line.split(';');_,z,*G=l.split();z=int(z);G=list(map(int,G))
   E=[]
   for i,j in combinations(range(n),2):
    if not G[i]>>j&1:continue
    if all((((1<<i)|(1<<j)|G[i]|G[j])&(3<<q)) for q in range(0,n,2)):
     E.append((i,j))
   assert len(E)==z
   conflict=[0]*z
   for i,j in combinations(range(z),2):
    a,b=E[i];c,d=E[j]
    if len({a,b,c,d})<4 or any(G[x]>>y&1 for x in (a,b) for y in (c,d)):continue
    conflict[i]|=1<<j;conflict[j]|=1<<i
   @lru_cache(None)
   def f(M):
    if not M:return 0
    candidates=[i for i in range(z) if M>>i&1]
    i=max(candidates,key=lambda i:(conflict[i]&M).bit_count())
    if not conflict[i]&M:return M.bit_count()
    Q=M^(1<<i)
    return max(f(Q),1+f(Q&~conflict[i]))
   z2=f((1<<z)-1)
   count+=z!=z2
   dst.write('A '+str(z2)+' '+' '.join(map(str,G))+';'+r)
 print(k,'tightened',count)
