from itertools import combinations
from collections import Counter
import json

def e(a,b):return tuple(sorted((a,b)))
def const(w): return min(q[i:]+q[:i] for q in (w,w[::-1]) for i in range(len(q)))
def es(w):return [e(a,b) for a,b in zip(w,w[1:]+w[:1])]
def corn(w):return [(a,*e(w[i-1],w[(i+1)%len(w)])) for i,a in enumerate(w)]
def rows():
 for D in (((1,2),),((1,2),(1,3)),((1,2),(1,3),(2,3))):
  E=set(e(0,x) for x in (1,2,3))|set(D)
  G=[sorted(v for v in range(4) if e(u,v) in E) for u in range(4)]
  cap=Counter({x:2 for x in E})
  angles=Counter()
  for u,g in enumerate(G):
   if len(g)==1:angles[(u,g[0],g[0])]=1
   elif len(g)==2:angles[(u,*g)]=2
   else:
    for a,b in combinations(g,2):angles[u,a,b]=1
  for b in (len(E)-3,len(E)-2):
   opts=set()
   def extend(w,used,ang):
    if len(w)>=2 and e(w[-1],w[0]) in E:
      if not (Counter(es(w))-cap) and not(Counter(corn(w))-angles):opts.add(const(w))
    if len(w)>=2*len(E)-2*(b-1):return
    for v in G[w[-1]]:
     if v<w[0] or used[e(v,w[-1])]==2:continue
     if len(w)>1:
      c=(w[-1],*e(w[-2],v))
      if ang[c]==angles[c]:continue
      ang[c]+=1
     edge=e(v,w[-1]);used[edge]+=1
     extend(w+(v,),used,ang)
     used[edge]-=1
     if len(w)>1:ang[c]-=1
   for u in range(4):extend((u,),Counter(),Counter())
   opts=[(w,Counter(es(w)),Counter(corn(w))) for w in sorted(opts)]
   def f(i,r,need,ang,A):
    if not r:
     if not need and not ang:yield (D,A)
     return
    for j,(w,v,c) in enumerate(opts[i:],i):
     if v-need or c-ang:continue
     yield from f(j,r-1,need-v,ang-c,A+[w])
   yield from f(0,b,cap,angles,[])

if __name__=='__main__':
 S=list(rows());print(Counter((len(D),len(A)) for D,A in S))
 json.dump(S,open('regions.json','w'))
