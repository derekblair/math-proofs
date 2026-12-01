from itertools import product
from pathlib import Path
B=[set(),set(),set(),{3},{1,2},{1,2,5},{1,3,4,6},{2,3,4,5,7}]
def verify(g):
 if max(map(len,g.values()))>3:return False
 def cycle(a,b,S,k):
  if k in (4,8,16,32) and a in g[b]:return True
  return k<32 and any(c>a and c not in S and cycle(a,c,S|{c},k+1) for c in g[b])
 if any(cycle(i,i,{i},1) for i in g):return False
 def chord(a,b,S,k):
  for c in g[b]-S:
   if c<15:
    if c<=a:continue
    d=min(c-a,15-c+a)
    if k==1 and d==1:continue
    if d not in B[k]:return True
   elif k<7 and chord(a,c,S|{c},k+1):return True
  return False
 return not any(chord(i,i,{i},1) for i in range(15))
def path(w):return [(x,y) for x,y in zip(w,w[1:])]
def run(m,l,k):
 outerlen=6-m;r=4+m
 known=[(i,(i+1)%15) for i in range(15)]+path([1,15,16,17,3])+path([0]+list(range(18,17+outerlen))+[r])
 p=(15,*range(30,29+l),17)
 H=path(p);n=0;surv=[]
 for loc in product((None,*p[1:-1]),repeat=k-1):
  used=[u for u in loc if u is not None]
  if len(set(used))!=len(used):continue
  if not used:continue # crossing endpoints
  q=(2,*(60+i if e is None else e for i,e in enumerate(loc)),16)
  K=path(q)
  if not ({frozenset(e) for e in H}&{frozenset(e) for e in K}):continue
  n+=1
  g={}
  for a,b in known+H+K:g.setdefault(a,set()).add(b);g.setdefault(b,set()).add(a)
  if verify(g):
   u=sorted(x for x in set(p[1:-1]+q[1:-1]) if len(g[x])<3)
   surv.append((loc,u))
 print(m,l,k,n,len(surv),surv)
for m in (0,1):
 for l in (3,5,7):
  for k in (2,3,4,5,6):
   run(m,l,k)
