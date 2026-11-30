from itertools import product
def walks(a,b,n):
 for mid in product((1,2,3),repeat=n-1):
  w=(a,*mid,b)
  if all(x!=y for x,y in zip(w,w[1:])):
   yield tuple(x^y for x,y in zip(w,w[1:]))
def load(xs,ws):
 out=[0]*6
 for x,w in zip(xs,ws):out[w]^=x
 return tuple(out)
for c in (1,2,3):
 for a in (x for x in (1,2,3) if x!=c):
  b=a^c
  for e in (a,b):
   assert any(w[1]==e and any(w[j]!=c for j in (0,2)) for w in walks(a,b,3))
  assert any(w[1]==w[3] and len(set(w[::2]))>1 for w in walks(a,b,5))
for k in (3,4,5):
 ws=tuple(s for j in range(k) for s in (None,2+j))[:-1]
 target=load((1,)*len(ws),[0 if x is None else x for x in ws])
 ans=set()
 for c in walks(2,3,len(ws)):
  if load(c,[0 if x is None else x for x in ws])!=target:continue
  for ds in product(*[tuple(t for t in (1,2,3) if t!=c[j]) for j in range(0,len(ws),2)]):
   v=0
   for d in ds:v^=d
   ans.add(v)
 assert ans == ({2,3} if k%2 else {0,1}), (k,ans)
print('six palette controls and all three separating boundary fixtures passed')
