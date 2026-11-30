from general import *
from collections import Counter

def graph(r, ds):
 n=r+6
 arcs=((7,1,2),(1,2,1),(2,3,1),(3,5,2),(5,6,1),(6,7,1))if r==2 else((8,1,2),(1,2,1),(2,4,2),(4,5,1),(5,7,2),(7,8,1))
 D=set()
 def add(a,b):D.add(tuple(sorted((a,b))))
 def path(q):
  for a,b in zip(q,q[1:]):add(a,b)
 for i in range(n):add(i,(i+1)%n)
 if r==2:add(0,4)
 else:
  for i in range(3):add(n,3*i)
 K=n+int(r==3); F=K+6
 for i,(a,b,h) in enumerate(arcs):
  add(a,K+i)
  p=list(range(F,F+ds[i]-h-3));F+=len(p)
  path([K+i]+p+[K+(i+1)%6])
 # Expand the one marked vertex into a literal triangle.
 m=0 if r==2 else n
 ne=sorted(a+b-m for a,b in D if m in (a,b))
 assert len(ne)==3
 Q=(m,F,F+1)
 D={e for e in D if m not in e}
 for i,v in enumerate(ne):add(Q[i],v);add(Q[i],Q[(i+1)%3])
 H={v:set()for v in range(F+2)}
 for a,b in D:H[a].add(b);H[b].add(a)
 return H,D
def cycle_counts(H):
 sizes=Counter()
 for root in H:
  def go(v,p):
   for w in H[v]:
    if w==root and len(p)>=3 and p[1]<v:sizes[len(p)]+=1
    elif w>root and w not in p:go(w,p+(w,))
  go(root,(root,))
 return sizes
for r,V in [(2,(8,15,15,7,15,15)),(3,(6,18,18,18,18,18))]:
 H,D=graph(r,V); S=cycle_counts(H)
 assert not set(S)&set(BAD)
 assert all(2<=len(t)<=3 for t in H.values())
 assert sum(x>=8 for x in V)>r
 print('literal extra-high ring',r,V,'vertices',len(H),'edges',len(D),'open ports',sum(len(L)==2 for L in H.values()),'cycles',sum(S.values()),'lengths',sorted(S))
