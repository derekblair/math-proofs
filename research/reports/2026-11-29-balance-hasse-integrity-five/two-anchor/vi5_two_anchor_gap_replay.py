from vi5_two_anchor_export import *
from fractions import Fraction
from math import factorial
from random import Random
from functools import cache
f=factorial
R=Random(776146)
def exact(cats,ordered,test):
 V,C=assemble(cats,ordered);n=len(V);P=[sum(1<<a for a,b in C if b==j) for j in V]
 full=(1<<n)-1
 @cache
 def count(mask):
  if mask==full:return 1
  return sum(count(mask|1<<i) for i in V if not mask>>i&1 and not P[i]&~mask)
 @cache
 def orient(mask,x,y):
  if mask>>x&1:return count(mask)
  if mask>>y&1:return 0
  return sum(orient(mask|1<<i,x,y) for i in V if not mask>>i&1 and not P[i]&~mask)
 local=[j for i in test for j in range(2+sum(s for s,_ in cats[:i]),2+sum(s for s,_ in cats[:i+1]))]
 lab=[0,1]+local
 pairs,data=stats([cats[i] for i in test],ordered)
 for k in range(len(pairs)+1):
  result=Fraction(0)
  for o in range(2):
   p={(0,0,0):Fraction(1)}
   for i in range(len(cats)):
    if i in test:continue
    size=cats[i][0]
    tmp=defaultdict(Fraction)
    for (a,b,c),val in p.items():
     for (x,y),value in stats([cats[i]],ordered)[1][o].items():
      z=size-x-y
      tmp[(a+x,b+y,c+z)]+=val*Fraction(value[0],f(x)*f(y)*f(z))
    p=tmp
   size=len(local)
   for (a,b,c),val in p.items():
    for (x,y),value in data[o].items():
     z=size-x-y
     result+=val*Fraction(value[k]*f(a+x)*f(b+y)*f(c+z),f(x)*f(y)*f(z))
  manual=count(0) if k==0 else orient(0,*(lab[j] for j in pairs[k-1]))
  assert result==manual,(ordered,cats,test,k,result,manual)
 return len(pairs)
tot=0
for ordered in (False,True):
 C,adj=get_graph(ordered)
 for _ in range(100):
  ids=[]
  available=(1<<len(C))-1
  for _ in range(R.randrange(1,5)):
   if not available:break
   choices=[i for i in range(len(C)) if available>>i&1]
   i=R.choice(choices);ids.append(i);available&=adj[i]
  samples=[(i,) for i in range(len(ids))]+list(combinations(range(len(ids)),2))
  tot+=exact([C[i] for i in ids],ordered,R.choice(samples))
print('200 exact posets, independently checked pair events:',tot)
