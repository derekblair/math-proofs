from itertools import product,permutations,combinations_with_replacement
from functools import cache
MASK=(1<<31)-1
T={4,8,16,32}
def has(m,k):
 return k>=0 and (m>>k)&1
@cache
def add(A,B):
 R=0
 while A:
  b=A&-A;A-=b
  R|=B<<(b.bit_length()-1)
 return R&MASK
@cache
def ps(K):
 return sorted(set(permutations(K)))
def combine(pss):
 for a,b,c in product(*(ps(s) for s in pss)):
  U=add(add(a[2],b[2]),c[2])
  if any(has(U,k-3) for k in T):continue
  R=[]
  for x,y,z in ((a,b,c),(b,c,a),(c,a,b)):
   R.append(((add(x[1],y[0])<<1)|(add(add(x[0],z[2]),y[1])<<2))&MASK)
  yield tuple(sorted(R))
S={(1,1,1)}
k=0
while 1:
 k+=1
 G={r for pos in combinations_with_replacement(sorted(S),3) for r in combine(pos)}
 N=G-S
 print(k,len(S),len(N),flush=True)
 if not N:break
 S|=N
 assert len(S)<=4
assert sorted(S)==[(1,1,1),(6,6,6),(120,124,124),(32736,32760,32760)]
print(sorted(S))
def P(m):return [i for i in range(31) if has(m,i)]
def outside(mode):
 g={}
 def add(a,b):g.setdefault(a,set()).add(b);g.setdefault(b,set()).add(a)
 def path(W):
  for a,b in zip(W,W[1:]):add(a,b)
 path([*range(15),0]);path([1,15,16,17,3])
 k=6-mode
 path([0,*range(18,17+k),4+mode])
 def S(a,b):
  def rec(U):
   v=U[-1]
   if v==b:
    yield len(U)-1
    return
   for n in g[v]:
    if n not in U:yield from rec(U+(n,))
  return sorted(set(rec((a,))))
 return [S(15,16),S(15,17),S(16,17)]
for m in (0,1):
 O=outside(m)
 print('outside',m,O)
 for z in sorted(S):
  count=0;wit=[]
  for A in ps(z):
   Z=[(i,a,b,a+b+2) for i,(J,K) in enumerate(zip(A,O)) for a in P(J) for b in K if a+b+2 in T]
   if Z:count+=1;wit.append(min(Z))
  print(z,count,len(ps(z)),wit)
  assert count==len(ps(z))
