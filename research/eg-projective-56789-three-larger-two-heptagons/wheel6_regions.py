from itertools import combinations, permutations, product
from collections import Counter
import json
n=6
edge=lambda a,b:tuple(sorted((a,b)))
ring={edge(i,(i+1)%n) for i in range(n)}
possible=sorted(set(combinations(range(n),2))-ring)
norm=lambda w:min(z[i:]+z[:i] for z in (w,w[::-1]) for i in range(len(w)))
def rows():
 for k in range(7):
  for J in combinations(possible,k):
   omap=[]
   for v in range(n):
    omap.append([(edge(v,(v-1)%n),*p,edge(v,(v+1)%n)) for p in permutations([x for x in J if v in x])])
   found=set()
   for order in product(*omap):
    corner={}
    for v,P in enumerate(order):
     for x,y in zip(P,P[1:]):
      corner[v,x,1]=(v,y,0);corner[v,y,0]=(v,x,1)
    base={}
    for x,y in ring:
     a,=[p for p in ((x,(x,y),0),(x,(x,y),1)) if p in corner]
     b,=[p for p in ((y,(x,y),0),(y,(x,y),1)) if p in corner]
     base[a]=b;base[b]=a
    for twist in product((0,1),repeat=k):
     across=base.copy()
     for (x,y),t in zip(J,twist):
      for d in (0,1):
       a=(x,(x,y),d);b=(y,(x,y),d^t)
       across[a]=b;across[b]=a
     todo=set(corner); walks=[]
     while todo:
      a=min(todo); b=a;walk=[]
      while True:
       walk.append(b[0])
       c=corner[b]
       todo.remove(b);todo.remove(c)
       b=across[c]
       if b==a:break
      walks.append(norm(tuple(walk)))
     if len(walks) not in (k,k+1):continue
     assert min(map(len,walks))>=3
     found.add(tuple(sorted(walks)))
   for w in sorted(found):yield J,w
if __name__=='__main__':
 S=list(rows()); print(len(S),Counter(map(lambda p:len(p[0]),S)))
 json.dump(S,open('wheel6_regions.json','w'))
