from collections import Counter
from functools import cache
from itertools import combinations,product
from random import Random
from rank_gate import K
rng=Random(90671)
def shape(s):
 if len(s)==1:return s[0]
 k=rng.randrange(1,len(s))
 return shape(s[:k]),shape(s[k:])
def paint(t,s,C):
 if isinstance(t,int):
  C[t]=s
  return
 p=[x for x in (1,2,3) if x!=s]
 if rng.getrandbits(1):p.reverse()
 paint(t[0],p[0],C);paint(t[1],p[1],C)
def allpaint(t,s):
 if isinstance(t,int):
  yield {t:s};return
 for x in range(1,4):
  if x==s:continue
  for a,b in product(allpaint(t[0],x),allpaint(t[1],x^s)):
   yield a|b
def xor(xs):
 z=0
 for w in xs:z^=w
 return z
controls=0
for n in range(4,10):
 for _ in range(8):
  L=list(range(1,n));rng.shuffle(L);T=shape(L)
  A=[{0:s}|x for s in range(1,4) for x in allpaint(T,s)]
  assert len({tuple(x[i] for i in range(n)) for x in A})==len(A)==3*2**(n-2)
  for k in range(2,n+1):
   for S in combinations(range(n),k):
    B=Counter(tuple(a[i] for i in S) for a in A)
    for p,w in B.items():
     gain=bool(xor(p) or k>=3 and len(set(p))==1)
     assert w*3*2**(k-2+gain)<=len(A)
    controls+=1

def vec(c,u,v):
 return (c<<(2*u))^(c<<(2*v))
def matrix(xs):
 R={}
 for i,x in enumerate(xs):
  bit=1<<i
  while x:
   b=x.bit_length()-1
   if b not in R:
    R[b]=(x,bit);break
   y,h=R[b]
   bit^=h;x^=y
 return R
def solve(R,x):
 ans=0
 while x:
  y,m=R[x.bit_length()-1];x^=y;ans^=m
 return ans
# Construct actual colored cubic twigs recursively and retain exact XOR
# profiles of both marks at their fixed root.
@cache
def represent(t,s):
 if isinstance(t,int):return {s if t==0 else 0:(s,)}
 out={}
 for c in range(1,4):
  if c==s:continue
  for (a,A),(b,B) in product(represent(t[0],c).items(),represent(t[1],s^c).items()):
   out[a^b]=(s,A,B)
 return out
def sumtwig(t,code):
 z=code[0]
 if isinstance(t,int):
  assert len(code)==1
  return (z,0) if t==0 else (0,z)
 _,a,b=code
 assert a[0]^b[0]==z and {a[0],b[0],z}=={1,2,3}
 r,s=sumtwig(t[0],a);u,v=sumtwig(t[1],b)
 return r^u,s^v
trees=[(0,1),(0,(1,0)),((0,1),(1,0)),((0,(1,1)),(1,(0,1)))]
tries=0;maximum=0
for n in range(96):
 L=list(range(15+n%8));rng.shuffle(L);T=shape(L)
 for rep in range(1,200):
  R={};rootc=rng.randrange(1,4);paint(T,rootc,R)
  columns=[vec(R[j],u,v) for j,(u,v) in enumerate(K)]
  B=matrix(columns)
  if len(B)==10:break
 else:raise AssertionError('test bound, not used as theorem')
 maximum=max(maximum,rep);tries+=rep
 # Start from a physical expansion and correct an arbitrary balanced target.
 currents=[0]*6;currents[-1]^=rootc
 orient=[]
 for j,(u,v) in enumerate(K):
  a=next(x for x in range(1,4) if x!=R[j]);orient.append(a)
  currents[u]^=a;currents[v]^=a^R[j]
 for j in L:
  if j>=15:currents[j%6]^=R[j]
 d=[rng.randrange(4) for _ in range(5)]
 d.append(xor(d))
 raw=xor((a^b)<<(2*i) for i,(a,b) in enumerate(zip(d,currents)))
 mask=solve(B,raw)
 actual=[0]*6;actual[-1]^=rootc
 for j in L:
  if j>=15:actual[j%6]^=R[j]
 for j,(u,v) in enumerate(K):
  a=orient[j]^(R[j] if mask>>j&1 else 0)
  t=trees[j%len(trees)]
  x,y=sumtwig(t,represent(t,R[j])[a])
  actual[u]^=x;actual[v]^=y
 assert actual==d
print('exact small physical colouring probability controls',controls)
print('96 actual complete pair shapes, arbitrary balanced demands and nested twig loads verified; trials',tries,'max',maximum)
