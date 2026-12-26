from math import comb,prod
from functools import cache
g=[1,1,2,5,14,51,267,2328,56092,10494213,49487367289]
@cache
def gl(n,q=2): return prod(q**n-q**i for i in range(n))
@cache
def fixed(s,j):
 k=2**j
 def mults(i,left):
  if i>k:
   if left==0:yield ()
   return
  for x in range(left//i+1):
   for y in mults(i+1,left-i*x): yield (x,)+y
 result=0
 for m in mults(1,s):
  exp=sum(sum(m[i:])**2 for i in range(k))
  semi=sum(x*x for x in m)
  den=2**(exp-semi)*prod(gl(x) for x in m)
  v,r=divmod(gl(s),den);assert not r
  result+=v
 return result
def G(a):
 if a<=10:return g[a]
 total=0
 for d in range(1,a+1):
  b=max(10,d)
  N=d*(d+1)//2
  if d<=10:
   total+=g[10]*2**sum(N+d*(i-d) for i in range(b,a))
  else:
   j=a-d
   total+=(3*(d//2+1) if j else 1)*2**sum(N+d*i for i in range(1,j))
 return total

def mul(a,b):
 i,j=divmod(a,2);p,q=divmod(b,2)
 return 2*((i+(3 if j else 1)*p)%8)+(j^q)
def tr(a,x):
 i,j=divmod(a,2)
 v,w=x
 if j:w=-w
 for _ in range(i):v,w=(v-w)%3,(v+w)%3
 return v%3,w%3
lines=[(1,0),(0,1),(1,1),(1,2)]
def dualperm(a):
 f,g=tr(a,(1,0));u,v=tr(a,(0,1))
 # Pullback of characters by a is transpose; orbit constraints unchanged by reversing products.
 return tuple(next(k for k,(b,c) in enumerate(lines) if (y,z)==(b,c) or (y,z)==(2*b%3,2*c%3))
              for y,z in (((f*w+g*x)%3,(u*w+v*x)%3) for w,x in lines))
P=[dualperm(a) for a in range(16)]
def closure(S):
 S=set(S)
 while True:
  U=S|{mul(a,b) for a in S for b in S}
  if S==U:return frozenset(S)
  S=U
subs=[frozenset({0})]
for S in subs:
 for x in range(16):
  T=closure([*S,x])
  if T not in subs:subs.append(T)
print("SD16 total subgroups",len(subs))
assert len(subs)==15
assert len(subs)<=32
@cache
def comp(t,i=4):
 if i==1:return [(t,)]
 return [(h,)+y for h in range(t+1) for y in comp(t-h,i-1)]
@cache
def klass(s,p):
 if p==0:return int(s==0)
 return sum(klass(s-p*i,p-1) for i in range(s//p+1))
def fact(n):return prod(range(1,n+1))
def subcount(a):
 D={}
 for T in subs:
  j=len(T).bit_length()-1;k=a-j
  if k<2:continue
  cyc=any(len(closure((0,t)))==len(T) for t in T)
  cc=len([t for t in T if t%2==0])
  gen=0 if j==0 else 1 if cyc else 2
  rels=0 if j==0 else 1 if cyc else 3
  per=[P[t] for t in T]
  for m in range(2,(k if a<=20 else min(k,16 if a in (22,23,24) else 14))+1,2):
   r=m//2;c=k-m
   for h in range(1,r+1):
    for ts in comp(h):
     if any(ts[i]!=ts[p[i]] for p in per for i in range(4)):continue
     for ys in comp(r-h):
      if any(ys[i]!=ys[p[i]] for p in per for i in range(4)):continue
      for s in range(c+1):
       x=c-s
       mix=x*sum(t*t for t in ts)
       for i in range(4):
        vv=s*ts[i]+ts[i]+comb(ts[i],2)+sum(ts[l]*ts[p] for l in range(4) for p in range(l+1,4) if i not in (l,p))
        mix+=2*ys[i]*vv+2*comb(ys[i],2)*(s+ts[i])+x*(2*ts[i]+1)*ys[i]
        mix+=2*sum(ys[i]*ys[l]*sum(ts[p] for p in range(4) if p not in (i,l)) for l in range(i+1,4))
       raw=2**(s*x*c//2)
       rel=G(c)*2**(x*(2*c-x))
       fixedcap=1 if not gen else fixed(s,j) if cyc else gl(s)*klass(s,cc)
       lifting=2**(gen*(s*x+h*(x+sum(ys)*2))+rels*c)
       head=prod(gl(t,4) for t in ts)**gen
       cnt=2**mix*min(raw,rel)*fixedcap*lifting*head*fact(x+sum(ys))//(fact(x)*prod(fact(y) for y in ys))
       D[m]=D.get(m,0)+cnt
 return D
source=[2,5,14,50,197,1045,8681,157877]
assert all(x<g[min(a+4,10)] for a,x in enumerate(source))
print('cofactor9 complete catalogue a0..7 PASS')
import json
actual=json.dumps({a:{m:x.bit_length() for m,x in subcount(a).items()} for a in range(8,29)},sort_keys=True,separators=(',',':'))
assert json.loads(actual)==json.loads("{\"8\":{\"2\":44,\"4\":40,\"6\":38,\"8\":19},\"9\":{\"2\":63,\"4\":51,\"6\":55,\"8\":40},\"10\":{\"2\":87,\"4\":66,\"6\":73,\"8\":66,\"10\":34},\"11\":{\"2\":118,\"4\":87,\"6\":91,\"8\":92,\"10\":65},\"12\":{\"2\":153,\"4\":113,\"6\":110,\"8\":119,\"10\":102,\"12\":57},\"13\":{\"2\":192,\"4\":146,\"6\":131,\"8\":146,\"10\":140,\"12\":100},\"14\":{\"2\":241,\"4\":185,\"6\":159,\"8\":173,\"10\":178,\"12\":151,\"14\":88},\"15\":{\"2\":315,\"4\":229,\"6\":195,\"8\":200,\"10\":216,\"12\":201,\"14\":145},\"16\":{\"2\":386,\"4\":279,\"6\":238,\"8\":229,\"10\":253,\"12\":251,\"14\":212,\"16\":131},\"17\":{\"2\":469,\"4\":352,\"6\":287,\"8\":267,\"10\":291,\"12\":301,\"14\":277,\"16\":204},\"18\":{\"2\":562,\"4\":426,\"6\":342,\"8\":315,\"10\":329,\"12\":351,\"14\":341,\"16\":289,\"18\":184},\"19\":{\"2\":668,\"4\":511,\"6\":418,\"8\":369,\"10\":368,\"12\":401,\"14\":405,\"16\":368,\"18\":275},\"20\":{\"2\":786,\"4\":607,\"6\":497,\"8\":434,\"10\":418,\"12\":452,\"14\":470,\"16\":447,\"18\":380,\"20\":253},\"21\":{\"2\":918,\"4\":716,\"6\":586,\"8\":509,\"10\":479,\"12\":502,\"14\":534},\"22\":{\"2\":1065,\"4\":836,\"6\":686,\"8\":593,\"10\":548,\"12\":554,\"14\":598,\"16\":608},\"23\":{\"2\":1226,\"4\":971,\"6\":799,\"8\":687,\"10\":627,\"12\":618,\"14\":663,\"16\":689},\"24\":{\"2\":1402,\"4\":1118,\"6\":923,\"8\":793,\"10\":717,\"12\":692,\"14\":727,\"16\":770},\"25\":{\"2\":1596,\"4\":1283,\"6\":1063,\"8\":909,\"10\":817,\"12\":777,\"14\":794},\"26\":{\"2\":1807,\"4\":1461,\"6\":1215,\"8\":1041,\"10\":930,\"12\":876,\"14\":872},\"27\":{\"2\":2035,\"4\":1658,\"6\":1385,\"8\":1184,\"10\":1054,\"12\":985,\"14\":963},\"28\":{\"2\":2283,\"4\":1871,\"6\":1567,\"8\":1343,\"10\":1193,\"12\":1105,\"14\":1069}}")
print('E9 exact signed mover cap fixture PASS',len(json.loads(actual)))
