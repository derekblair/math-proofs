import sys
from collections import defaultdict
D=defaultdict(set)
for line in open(sys.argv[1]):
 f,c=line.split();d=[i for i in range(4) if int(c[1<<i])>0]
 if len(d)!=2:continue
 p=int(f,16);L=set()
 for x in range(64):
  if p>>x&1:
   col=[(x>>(2*j))&3 for j in range(3)];col.append(1^col[0]^col[1]^col[2]);L.add(col[d[0]])
 if len(L)==4:continue
 m=sum(1<<i for i in d)
 D[tuple(sorted(L))].add(tuple(int(c[j]) for j in [0,1<<d[0],1<<d[1],m]))
assert dict(D)=={(2,3):{(0,1,1,1)},(0,2,3):{(0,2,1,1)}},D
print('PASS two nonfull two-label shape/cut rows',dict(D))
