from pathlib import Path
import sys
from itertools import combinations
def fibers(xs):
 if not xs:yield ();return
 a,*tail=xs
 for b,c in combinations(tail,2):
  for sub in fibers([x for x in tail if x not in (b,c)]):
   yield ((a,b,c),)+sub
rows=[]
for groups in fibers(list(range(9))):
 ep=set()
 for group in groups:
  for i,j in combinations(group,2):ep.add(frozenset([i,j]))
 rows.append(ep)
assert len(rows)==280
fine={tuple(map(int,s.split(','))) for s in Path(sys.argv[1]).read_text().splitlines()}
left={tuple(map(int,q.split(','))):int(n) for q,n in (s.split() for s in Path(sys.argv[2]).read_text().splitlines())}
def t(q,i,j,r,k):
 x=q.copy();x[i]-=r;x[j]-=k;x.append(r+k)
 return tuple(sorted(a for a in x if a))
ct=[0,0];mass=[0,0]
for q,w in left.items():
 q=list(q);p=[(i,j) for i in range(len(q)) for j in range(len(q)) if i!=j]
 a=any(t(q,i,j,1,k) in fine for i,j in p for k in range(1,q[j]+1))
 if a:
  ct[0]+=1;mass[0]+=w
  print('one',','.join(map(str,q)),w,sep='\t')
  continue
 E={frozenset([i,j]) for i,j in p for r in (2,3) if q[i]>=r
    for k in (range(2,q[j]+1) if r==2 else range(3,min(4,q[j])+1)) if t(q,i,j,r,k) in fine}
 if E and all(E & es for es in rows):
  ct[1]+=1;mass[1]+=w
  print('23',','.join(map(str,q)),w,sep='\t')
print("TOTAL",ct,mass,sum(mass),114259599+sum(mass))
