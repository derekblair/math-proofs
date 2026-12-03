from functools import cache
from collections import Counter
from sys import argv
import json
from shape_replay import graph
G=int(argv[1])
base=graph([1,1,2,2,1,29],[1,1,G],())
@cache
def term(e):
 a,b,s=e
 assert 4<=a<b<34 and 0<=s<7
 edges=frozenset((7*a+i,7*b+(i+s)%7) for i in range(7))
 assert not (edges&base.keys())
 return edges
k=0;c=Counter();all_seen=set()
with open(argv[2]) as h:
 for line in h:
  n,row,C=json.loads(line);row=tuple(map(tuple,row))
  assert row not in all_seen and len(row)>=3 and tuple(sorted(row))==row
  all_seen.add(row)
  assert len({x for a,b,_ in row for x in (a,b)})==2*len(row)
  assert n in (4,8,16,32) and len(C)==len(set(C))==n and 0<=min(C)<=max(C)<238
  E={tuple(sorted((a,b))) for a,b in zip(C,C[1:]+C[:1])}-base.keys()
  for o in row:
   z=term(o)&E
   assert 1<=len(z)<=2
   E-=z
  assert not E
  k+=1;c[n]+=1
print('verified distinct literal supports',k,dict(sorted(c.items())))
