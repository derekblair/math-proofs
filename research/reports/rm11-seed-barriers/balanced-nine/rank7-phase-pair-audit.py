from collections import defaultdict
from itertools import product
from random import Random
R=Random(527)
def subsets(m):
 s=m
 while True:
  yield s
  if not s:return
  s=(s-1)&m
for case in range(3000):
 f=[R.randrange(1,256) for _ in range(4)];common=f[0]&f[1]&f[2]&f[3];core=R.randrange(256)&common
 # Sites not in the common core can be chosen independently on the last channel.
 a=core&-core
 def norm(x):
  y=x&core
  return y^core if y&a else y
 vals=[]
 for g in f:
  v=[x for x in subsets(g) if not(x&(g&-g))];R.shuffle(v);vals.append(v[:min(6,len(v))])
 shift=R.randrange(256)
 dd=set(vals[3])
 def bankNorm(y):
  return y^f[3] if y&(f[3]&-f[3]) else y
 old={(w,x,y,z) for w,x,y in product(*vals[:3])
       for e in subsets(f[3]&~core) if bankNorm(z:=norm(w^x^y^shift)|e) in dd}
 for choice in [(0,1,2,3),(0,2,1,3),(0,3,1,2)]:
  p,q,t,u=choice;h=defaultdict(list);new=set()
  for X,Y in product(vals[p],vals[q]):h[norm(X^Y)].append((X,Y))
  for X,Y in product(vals[t],vals[u]):
   for a0,a1 in h[norm(X^Y^shift)]:
    W=[0]*4
    W[p]=a0;W[q]=a1;W[t]=X;W[u]=Y
    d=W[3]
    if core:
     if d&a: W[3]^=f[3]
     new.add(tuple(W))
    else:
     new.add(tuple(W))
     W[3]^=f[3];new.add(tuple(W))
  assert old==new,(case,old,new)
print('VERIFIED 3,000 phase fixtures, all three pairings, both core regimes')
