from itertools import combinations
from collections import Counter
from functools import lru_cache
N=64
def parity(x):return x.bit_count()&1
def embed(x):return x|((1^parity(x))<<6)
def rank(L):
 p={}
 for x in L:
  while x:
   t=x.bit_length()-1
   if t not in p:p[t]=x;break
   x^=p[t]
 return len(p)
def H(f):
 f=f[:]
 for b in (1,2,4,8,16,32):
  if b>=len(f):break
  for x in range(len(f)):
   if not x&b:f[x],f[x^b]=f[x]+f[x^b],f[x]-f[x^b]
 return f
def bits_below(mask):
 s=mask
 while True:
  yield s
  if not s:break
  s=(s-1)&mask
def subspaces(d):
 from itertools import product
 for pivot in combinations(range(6),d):
  forbidden=sum(1<<p for p in pivot)
  av=[((1<<p)-1)&~forbidden for p in pivot]
  for row in product(*(bits_below(a)for a in av)):
   yield tuple(x|(1<<p)for x,p in zip(row,pivot))
def support(B):
 L=[0]
 for b in B:L += [x^b for x in L]
 return L
@lru_cache(None)
def form_choices(d,basis):
 M=list(basis)+[0]*(7-d)
 def R(a,b):
  return rank([v^((b if a>>i&1 else 0)^(a if b>>i&1 else 0))for i,v in enumerate(M)])==6
 out=[]
 if 7-d>=2 and R(1<<d,1<<(d+1)):out.append(())
 if d<7:
  for a in range(1,1<<d):
   if R(a,1<<d):out.append((a,))
 for a in range(1,1<<d):
  for b in range(a+1,1<<d):
   if b<(a^b) and R(a,b):out.append((a,b,a^b))
 return out
counts=Counter();examples=[]
for d in (4,5,6):
 for B in subspaces(d):
  L=support(B);Z=set();M=[]
  for b in B:
   v=embed(b)^embed(0)
   M.append(sum(parity(v&(embed(b1)^embed(0)))<<i for i,b1 in enumerate(B)))
  C=form_choices(d,tuple(M))
  counts[d,'subspaces']+=1
  for offset in range(N):
   if offset in Z:continue
   X=[embed(x^offset)for x in L];Z.update(x^offset for x in L)
   W=[H([(-1)**((x.bit_count()//2)+(x>>i&1))for x in X])for i in range(8)]
   counts[d,'cosets']+=1
   for z in C:
    counts[d,len(z),'rank6']+=1
    v=[(w[0]-sum(w[j]for j in z))*(1<<(6-d))for w in W]
    assert all(x in (-16,0,16) for x in v)
    if min(v)>=0:
     counts[d,len(z),'pins']+=1
     if len(examples)<20:examples.append((d,B,offset,z,v))
print('terminal',dict(counts))
for t in examples:print('feasible',t)
assert sum(v for k,v in counts.items() if len(k)==3 and k[-1]=='rank6')==3864
assert not examples
