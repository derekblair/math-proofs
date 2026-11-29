"""Independent literal tests of the two-arm conditional transfer."""
from itertools import product
from functools import cache
from random import Random

@cache
def flux(t,c):
 if isinstance(t,int):return {c<<(2*t)}
 a,b=t;u,v=[i for i in (1,2,3) if i!=c]
 return {x^y for l,r in ((u,v),(v,u)) for x in flux(a,l) for y in flux(b,r)}
def cut_values(tree):
 inner=0;edges=[]
 def build(t):
  nonlocal inner
  if isinstance(t,int):return ('lab',t)
  x=('in',inner);inner+=1
  for s in t:edges.append((x,build(s)))
  return x
 edges.append((('par',0),build(tree)))
 def cut(M):
  def side(z,P):
   k,i=z
   return 0 if k=='par' else ((M if k=='lab' else P)>>i)&1
  return min(4,min(sum(side(u,P)!=side(v,P) for u,v in edges) for P in range(1<<inner)))
 return [cut(m) for m in range(64)]
R=Random(165611)
def tree(leaf):
 if len(leaf)==1:return leaf[0]
 i=R.randrange(1,len(leaf))
 return tree(leaf[:i]),tree(leaf[i:])
def sample_set(allowed):
 x=list(allowed)
 if R.choice([0,1]):x.append(R.choice(x))
 R.shuffle(x);return tree(x)
for z in range(24):
 a=sample_set((0,1,2,3));b=sample_set((0,1,4,5))
 actual=flux((a,b),1)
 formula=set()
 for i,j in ((2,3),(3,2)):
  X={};Y={}
  for f in flux(a,i):X.setdefault(f&15,set()).add(f>>4)
  for f in flux(b,j):Y.setdefault(f&15,set()).add(f>>8)
  formula|={u|(v<<4) for k in X.keys()&Y.keys() for u,v in product(X[k],Y[k])}
 assert {f>>4 for f in actual if f&15==0}==formula
 C=cut_values((a,b)); L=cut_values(a);Q=cut_values(b)
 for m in range(16):
  expect=4
  for h in range(4):
   M=h|(m<<2)
   expect=min(expect,L[M]+Q[M],1+L[M^63]+Q[M^63])
  assert min(C[h|(m<<2)] for h in range(4))==expect
print('24 literal two-arm projected color checks and 384 conditional marked cuts: PASS')
