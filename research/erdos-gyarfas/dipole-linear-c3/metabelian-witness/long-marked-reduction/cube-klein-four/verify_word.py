from collections import Counter
from itertools import combinations

def calc(w,e=0):
 # state S^j(b)+ Σ f_k T^k v; when e=±1, restrict Tv=e v.
 def exp(k):return (e**(k%2) if e else 1,0 if e else k)
 def shift(f,j):
  C=Counter()
  for k,a in f.items():
   s,t=exp(k+j);C[t]+=s*a
  return Counter({k:a for k,a in C.items() if a})
 F=[(0,Counter())]
 for i,c in enumerate(w):
  t=(-1)**i;j,f=F[-1]
  if c=='1':j+=t;f=shift(f,t)
  if c=='2':
   f=Counter(f);f[0]+=t;f=shift(f,0)
  F.append((j,f))
 assert F[-1]==(0,{}) and len(w)%2==0
 assert {j for j,f in F}=={-1,0}
 assert all(a!=b for a,b in zip(w,w[1:]+w[:1]))
 mixed=set();pure=set()
 for (i,(p,u)),(j,(q,v)) in combinations(enumerate(F[:-1]),2):
  if (i-j)%2:continue
  if p>q:p,q,u,v=q,p,v,u
  D=Counter(u);D.subtract(v);D=shift(D,-p)
  key=tuple(sorted(D.items()))
  if p==q:
   assert key
   pure.add(min(key,tuple((k,-a) for k,a in key)))
  else:mixed.add(key)
 return len(w)+w.count('2'),pure,mixed
for w,e in [('010210212012',0),('012012',1),('010212',-1)]:
 l,p,m=calc(w,e);print(w,e,l,sorted(p),sorted(m))
 assert len(m)<= (8 if e==0 else 3)
 assert p==({((0,-1),),((1,-1),),((0,-1),(1,-1)),((0,-1),(1,1))} if e==0 else {((0,-1),)})
