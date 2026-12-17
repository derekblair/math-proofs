import random
from math import comb
from functools import lru_cache
def C(n,k):return comb(n,k) if n>=k>=0 else 0
def orders(P):
 r=len(P);full=(1<<r)-1
 def go(mask,path):
  if mask==full:yield path;return
  for j in range(r):
   if not mask>>j&1 and not P[j]&~mask:yield from go(mask|1<<j,path+[j])
 return go(0,[])
def ordercount(a,p):
 r=len(p)
 if not r:return 1
 l=[a[j][0] for j in p];u=[a[j][1] for j in p]
 for i in range(1,r):l[i]=max(l[i],l[i-1])
 for i in range(r-2,-1,-1):u[i]=min(u[i],u[i+1])
 if any(x>y for x,y in zip(l,u)):return 0
 # recurrence over consecutive blocks of selected strict-decrease violations
 f=[1]+[0]*r
 for b in range(1,r+1):
  f[b]=sum((-1)**(b-a-1)*f[a]*C(u[a]-l[b-1]+1,b-a) for a in range(b))
 return f[r]
def oracle(a,p):return sum(ordercount(a,o) for o in orders(p))
def transfer(n,a,p):
 r=len(p);full=(1<<r)-1
 cuts=sorted({0,n+1}|{x for l,u in a if l<=u for x in (l,u+1)})
 f=[0]*(full+1);f[0]=1
 for lo,hi in zip(cuts,cuts[1:]):
  H=sum(1<<j for j,(l,u) in enumerate(a) if l<=lo<=u);L=hi-lo
  out=f[:];v=f
  for d in range(1,r+1):
   nxt=[0]*(full+1)
   for I,w in enumerate(v):
    if not w:continue
    for j in range(r):
     b=1<<j
     if H&b and not I&b and not p[j]&~I:nxt[I|b]+=w
   if not any(nxt):break
   c=comb(L+d-1,d)
   for I,w in enumerate(nxt):out[I]+=c*w
   v=nxt
  f=out
 return f[-1]
def explicit(n,a,p):
 r=len(a);f=[0]*(1<<r);f[0]=1
 for g in range(n+1):
  for I,w in enumerate(f):
   if not w:continue
   for j,(l,u) in enumerate(a):
    if l<=g<=u and not I>>j&1 and not p[j]&~I:f[I|1<<j]+=w
 return f[-1]
from bisect import bisect_right
class Batch:
 def __init__(self,n,a,p):
  self.n=n;self.a=a;self.p=p;self.r=len(p);self.N=1<<self.r
  self.cuts=sorted({0,n+1}|{x for l,u in a if l<=u for x in (l,u+1)})
  self.H=[sum(1<<j for j,(l,u) in enumerate(a) if l<=x<=u) for x in self.cuts[:-1]]
  self.f=[[1]+[0]*(self.N-1)]
  for i,h in enumerate(self.H):
   self.f.append(self.combine(self.powers(self.f[-1],h,False),self.cuts[i+1]-self.cuts[i]))
  self.g=[None]*len(self.cuts);self.g[-1]=[0]*(self.N-1)+[1]
  for i in reversed(range(len(self.H))):
   self.g[i]=self.combine(self.powers(self.g[i+1],self.H[i],True),self.cuts[i+1]-self.cuts[i])
  self.e=self.f[-1][-1]
  assert self.e==self.g[0][0]
  self.cached=None
 def powers(self,v,h,reverse):
  seq=[v]
  for d in range(1,self.r+1):
   t=[0]*self.N
   for I in range(self.N):
    for j in range(self.r):
     b=1<<j
     if b&h and not b&I and not self.p[j]&~I:
      J=I|b
      if reverse:t[I]+=v[J]
      else:t[J]+=v[I]
   seq.append(t);v=t
  return seq
 def combine(self,seq,L):
  if L==0:return seq[0][:]
  out=[0]*self.N
  for d,v in enumerate(seq):
   c=comb(L+d-1,d)
   for I,w in enumerate(v):out[I]+=c*w
  return out
 def numer(self,F,G,j):
  return sum(f*g for I,(f,g) in enumerate(zip(F,G)) if I>>j&1)
 def at(self,j,h):
  i=bisect_right(self.cuts,h)-1
  if self.cuts[i]==h:return self.numer(self.f[i],self.g[i],j)
  if self.cached!=i:
   self.F=self.powers(self.f[i],self.H[i],False)
   self.G=self.powers(self.g[i+1],self.H[i],True)
   self.cached=i
  f=self.combine(self.F,h-self.cuts[i]);g=self.combine(self.G,self.cuts[i+1]-h)
  assert sum(x*y for x,y in zip(f,g))==self.e
  return self.numer(f,g,j)
 def crossing(self,j):
  if not self.e:return None
  k=next(i for i in range(1,len(self.cuts)) if 3*self.numer(self.f[i],self.g[i],j)>=self.e)
  lo,hi=self.cuts[k-1]+1,self.cuts[k]
  while lo<hi:
   h=(lo+hi)//2
   if 3*self.at(j,h)>=self.e:hi=h
   else:lo=h+1
  return lo,self.at(j,lo)
def clip(a,j,h):
 v=a[:];l,u=v[j];v[j]=(l,min(u,h-1));return v
class Poly(Batch):
 def prep(self,i):
  L=self.cuts[i+1]-self.cuts[i]
  F=self.powers(self.f[i],self.H[i],False);G=self.powers(self.g[i+1],self.H[i],True)
  vals=[[] for j in range(self.r)]
  for h in range(min(L,self.r)+1):
   f=self.combine(F,h);g=self.combine(G,L-h)
   v=[0]*self.r
   for I,(a,b) in enumerate(zip(f,g)):
    w=a*b
    for j in range(self.r):
     if I>>j&1:v[j]+=w
   for j in range(self.r):vals[j].append(v[j])
  self.polys=[]
  for v in vals:
   if L<self.r:self.polys.append(v)
   else:
    co=[]
    while v:
     co.append(v[0]);v=[b-a for a,b in zip(v,v[1:])]
    self.polys.append(co)
  self.poly_i=i
 def poly(self,j,i,x):
  if getattr(self,"poly_i",None)!=i:self.prep(i)
  L=self.cuts[i+1]-self.cuts[i]
  if L<self.r:return self.polys[j][x]
  ans=0;c=1
  for d,a in enumerate(self.polys[j]):
   ans+=a*c
   c=c*(x-d)//(d+1) if x>d else 0
  return ans
 def crossing_poly(self,j):
  if not self.e:return None
  k=next(i for i in range(1,len(self.cuts)) if 3*self.numer(self.f[i],self.g[i],j)>=self.e)
  L=self.cuts[k]-self.cuts[k-1];lo,hi=1,L
  while lo<hi:
   h=(lo+hi)//2
   if 3*self.poly(j,k-1,h)>=self.e:hi=h
   else:lo=h+1
  return self.cuts[k-1]+lo,self.poly(j,k-1,lo)
random.seed(9867)
polychecks=crossings=blocks=huge=zero=0
for trial in range(360):
 r=random.randrange(1,7);n=random.randrange(0,40) if trial<300 else 10**30
 p=[sum(1<<i for i in range(j) if random.randrange(3)==0) for j in range(r)]
 a=[tuple(sorted([random.randrange(n+1),random.randrange(n+1)])) for j in range(r)]
 if trial%13==0:a[random.randrange(r)]=(n+1,n)
 b=Poly(n,a,p);assert b.e==oracle(a,p);zero+=not b.e;huge+=n>40
 for i in range(len(b.H)):
  L=b.cuts[i+1]-b.cuts[i];blocks+=1
  for j in range(r):
   for x in {0,L,L//2,random.randrange(L+1)}:
    w=b.poly(j,i,x);h=b.cuts[i]+x
    assert w==b.at(j,h)==oracle(clip(a,j,h),p)
    polychecks+=1
 for j in range(r):
  c=b.crossing_poly(j);assert c==b.crossing(j)
  if c:crossings+=1
print('profiles 360, huge',huge,'zero',zero,'blocks',blocks,'polynomial queries',polychecks,'crossings',crossings)
n=10**30;b=Poly(n,[(0,n)],[0]);assert b.crossing_poly(0)==((n+3)//3,(n+3)//3)
print('huge uniform crossing',b.crossing_poly(0)[0])
