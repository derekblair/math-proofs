from itertools import combinations,product
from collections import Counter
from random import Random
G=tuple(combinations(range(6),2))[1:]
R=Random(8472)
def colours(T,s):
 if isinstance(T,int):
  yield {T:s};return
 for u in (1,2,3):
  if u==s:continue
  for A,B in product(colours(T[0],u),colours(T[1],u^s)):yield A|B
def rank(C):
 B={}
 for j,(u,v) in enumerate(G):
  c=C[j];x=c<<(2*u)^c<<(2*v)
  while x:
   k=x.bit_length()
   if k in B:x^=B[k]
   else:B[k]=x;break
 return len(B)
# Exactly one true two-selected-stem sibling pair: signature 02 and 03.
T=(0,1)
for t in range(2,14):T=(T,t)
hist=Counter(rank(C) for c in range(1,4) for C in colours(T,c))
assert sum(hist.values())==24576 and hist[10]>0
fail=sum(n*((1<<(10-k))-1) for k,n in hist.items())
assert fail*2048<=1993*sum(hist.values())
print('actual single-compound fixture all proper colorings:',sorted(hist.items()),'total dual failures',fail)

# Two true sibling groups in the chosen positive labelled order.
T=((0,1),(6,7))
for t in (2,3,4,5,8,9,10,11,12,13):T=(T,t)
hist=Counter(rank(C) for c in range(1,4) for C in colours(T,c))
assert sum(hist.values())==24576 and hist[10]>0
print('literal two-compound fixture rank profile:',sorted(hist.items()))

# Separate long pendant paths: at least three off-selection branches
# per chosen stem, but genuine cubic topology preserved.
fix={0,3,4,6,12}
slots=[]
for i in range(14):
 t=i
 if i in fix:
  for j in range(3):t=(t,100+3*i+j)
 slots.append(t)
T=(slots[0],slots[1])
for z in slots[2:]:T=(T,z)
def sample(T,s,C):
 if isinstance(T,int):C[T]=s;return
 u=R.choice([x for x in (1,2,3) if x!=s]);sample(T[0],u,C);sample(T[1],u^s,C)
X=[]
for j in range(384):
 c={};sample(T,R.randrange(1,4),c);X.append(rank(c))
assert max(X)==10
print('actual separated-tag control: rank ten',X.count(10),'of',len(X))
