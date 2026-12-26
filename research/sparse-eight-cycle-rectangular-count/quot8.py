from collections import Counter
from itertools import permutations
def blocks(E):
 V=set(x for e in E for x in e)
 for u in V:
  todo=V-{u}; C=[]
  while todo:
   seen={todo.pop()}
   while True:
    step={y for x,y in (*E,*[(b,a) for a,b in E]) if x in seen and y in todo}
    if not step:break
    seen|=step;todo-=step
   C.append(seen)
  if len(C)>1:
   for c in C:
    c=c|{u}
    yield from blocks([e for e in E if set(e)<=c])
   return
 yield V,E
def part(a):
 if len(a)==8:
  yield a; return
 for i in range(max(a)+2):yield from part(a+[i])
out={}
for p in part([0]):
 if max(p)==7 or any(p[i]==p[(i+1)%8] for i in range(8)):continue
 g=set(tuple(sorted((p[i],p[(i+1)%8]))) for i in range(8))
 for q,E in blocks(g):
  n=len(q)
  if n<3:continue
  a=min(tuple(sorted(tuple(sorted((im[x],im[y]))) for x,y in E))
       for perm in permutations(range(n)) for im in [dict(zip(q,perm))])
  out[n,a]=p
for (n,a),p in sorted(out.items()):print(n,len(a),a,p)
