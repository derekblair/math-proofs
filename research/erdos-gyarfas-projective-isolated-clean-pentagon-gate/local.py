from explore import *
from collections import Counter
from itertools import permutations
P=tuple(t for t in combinations_with_replacement(range(6),5) if ok(t))
A=(0,0,0,1); B=(0,1,1,3)
H={4:(A,B)}
for d in range(5,10): H[d]=tuple(t for t in combinations_with_replacement(range(6),d) if ok(t))

def sector(a):
 if a<2:return [(a,a)]
 if a in (3,5):return [(a-1,a-1)]
 return [(a,a+1),(a+1,a)]

def face_edge(P,a,b,A,B,high=7):
 # P contains a,b from its own angle; A,B are opposite face's sector types.
 # resulting tags over the shared edge are third(a,A), third(b,B).
 q=(third(a,A),third(b,B))
 if None in q:return
 rem=diff(P,(a,b))
 assert rem is not None
 for d in range(4,high+1):
  for V in H[d]:
   v=diff(V,(A,B))
   if v is not None and ok(rem+v+q):yield V

if __name__=='__main__':
 for i,p in enumerate(P):
  dic=Counter()
  mx=0
  for a,b in combinations_with_replacement(set(p),2):
   if diff(p,(a,b)) is None:continue
   r=set()
   for A1 in {v for w in sector(a) for v in w}:
    for B1 in {v for w in sector(b) for v in w}:
     r.update(face_edge(p,a,b,A1,B1))
   dic.update(len(x) for x in r);mx=max(mx,len(r))
  print(i,p,'may meet by degrees',sorted(dic.items()),'max edge palette',mx)
