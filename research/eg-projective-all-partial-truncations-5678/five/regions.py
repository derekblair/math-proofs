from itertools import combinations, product, permutations
from collections import Counter
import json
def e(a,b):return tuple(sorted((a,b)))
def const(w):return min(q[i:]+q[:i] for q in (w,w[::-1]) for i in range(len(q)))
def es(w):return [e(a,b) for a,b in zip(w,w[1:]+w[:1])]
def corn(w):return [(a,*e(w[i-1],w[(i+1)%len(w)])) for i,a in enumerate(w)]
def rows():
 EM=(((0,1),(0,2),(1,2),(0,3),(1,3),(0,4),(1,4)),
     ((0,1),(0,2),(1,2),(0,3),(1,3),(0,4),(2,4)),
     ((0,1),(0,2),(1,2),(0,3),(1,3),(0,4),(2,4),(3,4)))
 for z,D in enumerate(EM):
  E=set(D);G=[sorted(v for v in range(5) if e(u,v) in E) for u in range(5)]
  cap=Counter({x:2 for x in E});base=Counter({x:1 for x in es((0,1,2))});need=cap-base
  options=[]
  for u,g in enumerate(G):
   C=[]
   for h in permutations(g[1:]):
    R=(g[0],*h)
    if len(R)>2 and R[1]>R[-1]:continue
    C.append(Counter((u,*e(a,b)) for a,b in zip(R,R[1:]+R[:1])))
   options.append(C)
  for ang0 in product(*options):
   angles=Counter()
   for A in ang0:angles.update(A)
   first=Counter(corn((0,1,2)))
   if first-angles:continue
   angles-=first
   for b0 in (len(E)-4,len(E)-3):
    b=b0-1;opts=set()
    def extend(w,used,ang):
     if len(w)>=3 and e(w[-1],w[0]) in E and not (Counter(es(w))-need) and not(Counter(corn(w))-angles):
      opts.add(const(w))
     if len(w)>=sum(need.values())-3*(b-1):return
     for v in G[w[-1]]:
      if v<w[0] or used[e(v,w[-1])]==need[e(v,w[-1])]:continue
      if len(w)>1:
       c=(w[-1],*e(w[-2],v))
       if ang[c]==angles[c]:continue
       ang[c]+=1
      edge=e(v,w[-1]);used[edge]+=1
      extend(w+(v,),used,ang)
      used[edge]-=1
      if len(w)>1:ang[c]-=1
    for u in range(5):extend((u,),Counter(),Counter())
    opts=[(w,Counter(es(w)),Counter(corn(w))) for w in sorted(opts)]
    def f(i,r,n,ang,Z):
     if not r:
      if not n and not ang:yield (z,D,[(0,1,2),*Z])
      return
     for j,(w,v,c) in enumerate(opts[i:],i):
      if v-n or c-ang:continue
      yield from f(j,r-1,n-v,ang-c,Z+[w])
    yield from f(0,b,need,angles,[])
if __name__=='__main__':
 S=list(rows());print(Counter((z,len(A)) for z,D,A in S))
 json.dump(S,open('regions.json','w'))
