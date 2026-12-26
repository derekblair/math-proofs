from itertools import combinations,product
from collections import Counter
def pa(n):return n.bit_count()&1
def even(x):return x|(pa(x)<<8)
def span(B):
 S=[0]
 for b in B:S += [x^b for x in S]
 return S
def subs(mask):
 i=mask
 while True:
  yield i
  if not i:break
  i=(i-1)&mask
def spaces(d):
 for piv in combinations(range(8),d):
  pm=sum(1<<p for p in piv)
  for rr in product(*(subs(((1<<p)-1)&~pm) for p in piv)):
   yield pm,tuple(r|(1<<p) for p,r in zip(piv,rr))
def rank(L):
 B={}
 for v in L:
  while v:
   p=v.bit_length()-1
   if p not in B:B[p]=v;break
   v^=B[p]
 return len(B)
W=[[1-2*((1+(even(x).bit_count()//2)+(even(x)>>i))&1)for x in range(256)]for i in range(10)]
C=Counter();examples=[]
for d in (6,7):
 for pm,B in spaces(d):
  X=list(map(even,B));rows=[sum(pa(v&w)<<i for i,w in enumerate(X))for v in X]
  C[d,'spaces']+=1
  if rank(rows)!=6:continue
  S=span(B);C[d,'rank6']+=1
  for e in subs(255^pm):
   C[d,'cosets']+=1
   vals=[sum(w[e^x]for x in S)*(1<<(7-d)) for w in W]
   assert set(vals)<= {-16,0,16}
   if min(vals)>=0:
    C[d,'allowed']+=1
    if len(examples)<10:examples.append((B,e,vals))
print('terminal',dict(C))
for e in examples:print('allowed',e)
assert sum(v for k,v in C.items()if k[-1]=='cosets')==22270
assert not examples
