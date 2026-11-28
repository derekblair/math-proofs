"""Independent, small ASCII LRAT checker for positive RUP hints only."""
import sys
from pathlib import Path

def check(cnf,proof):
 data=Path(cnf).read_text().splitlines()
 head=data[0].split()
 M={i:tuple(map(int,line.split()[:-1])) for i,line in enumerate(data[1:],1)}
 assert int(head[3])==len(M)
 last=len(M)
 count=0
 for line in Path(proof).read_text().splitlines():
  a=line.split()
  sid=int(a[0]); assert a[-1]=='0'
  if a[1]=='d':
   for x in map(int,a[2:-1]):del M[x]
   continue
  assert sid>last;last=sid
  b=[int(x) for x in a[1:]]
  p=b.index(0); C=tuple(b[:p]); hints=b[p+1:-1]
  U=set(-l for l in C)
  ok=any(-l in U for l in U)
  for h in hints:
   assert h>0,(sid,h)
   W=set(M[h])
   assert not W&U,(sid,h)
   left={l for l in W if -l not in U}
   assert len(left)<=1,(sid,h,left)
   if not left:
    ok=True;break
   U.update(left)
  assert ok,(sid,C,hints)
  M[sid]=C
  count+=1
  if not C:return count
 raise ValueError('no empty clause')
if __name__=='__main__':
 print(check(*sys.argv[1:]))
