from collections import Counter
from math import factorial,prod
from fractions import Fraction as F
from itertools import combinations
def parts(a,n):
 if len(a)==n:yield a;return
 for i in range(max(a)+2):yield from parts(a+(i,),n)
C=Counter();M=Counter();D=Counter()
for n,closed in [(11,False),(10,True)]:
 for a in parts((0,),n):
  if len(set(a))!=6:continue
  pairs=list(zip(a,a[1:]+(a[:1] if closed else ())))
  if any(x==y for x,y in pairs):continue
  E={tuple(sorted(p)) for p in pairs}
  if len(E)!=10:continue
  V=set(a);deg=Counter(x for e in E for x in e);adj={v:{j if i==v else i for i,j in E if v in (i,j)} for v in V}
  eligible=[]
  for u,v in combinations(range(6),2):
   if (u,v) not in E and len(adj[u]|adj[v])==4 and not(adj[u]&adj[v]) and all(deg[x]==4 for x in V-{u,v}):
    eligible.append((u,v))
  if not eligible:continue
  assert len(eligible)==1
  u,v=eligible[0];key=tuple(sorted((deg[u],deg[v])))
  coef=prod((-1)**(c-1)*factorial(c-1) for c in Counter(a).values())
  C[n,key]+=1;M[n,key]+=coef;D[n,key,tuple(sorted(Counter(a).values()))]+=1
print('partition census',dict(sorted(C.items())))
print('fiber census',dict(sorted(D.items())))
print('labeled coefficients',dict(sorted(M.items())))
m=0
for key in [(1,3),(2,2)]:
 cf=F(M[11,key],2)+M[10,key]
 z=120*prod(key)*cf;m+=z
 print('split',key,'F coefficient',cf,'H(F) ordinary K5 contribution',z)
assert m==-2640
