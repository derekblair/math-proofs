from functools import cache
from itertools import product
d=3; k=6
@cache
def tr(w):
 s=[{0},set(),set()]
 for a in w:
  n=[set(),set(),set()]
  for c,t in enumerate(s,1):
   for e in range(1,4):
    if c!=e:n[e-1].update(z^((c^e)<<(2*a)) for z in t)
  s=n
 return tuple(map(frozenset,s[:2]))
@cache
def compr(w):
 s,t=tr(w)
 A=range(max(w)+1)
 for l in range(2,min(len(w)-1,d)+1):
  for g in product(A,repeat=l):
   p,q=tr(g)
   if p<=s and q<=t:return g
 return None
stats=[]; rules={}; surv=[()]
def norm(w):
 a=list(dict.fromkeys(w));return tuple(a.index(x) for x in w)
while surv:
 stats.append(len(surv)); nxt=[]
 for w in surv:
  for a in range(min(max(w,default=-1)+2,k)):
   v=w+(a,); p=0
   for i in reversed(range(len(v))):
    p^=1<<v[i]
    if i==len(w):continue
    if p.bit_count()<=1:break
    x=norm(v[i:]); g=compr(x)
    if g is not None:rules[x]=g;break
   else:nxt.append(v)
 surv=nxt
print(stats+[0])
for a,b in sorted(rules.items()):print("".join(map(str,a)),"".join(map(str,b)))
