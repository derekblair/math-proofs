#!/usr/bin/env python3
"""Exhaustive consecutive 3-full search, exact uint128 via NumPy uint64 limbs."""
import argparse, math, hashlib, sys, time, resource
import numpy as np
MASK=(1<<64)-1
MASK32=np.uint64((1<<32)-1)
DT=np.dtype([('hi','<u8'),('lo','<u8')])
# Independent crossing obstructions: p occurs in the indicated neighboring value
# to exact valuation 1 or 2. A boundary itself is a 3-full product of 2 and 5.
CROSS={10**22:((3,2),(89,1)),10**23:((3,2),(11,1)),
       4*10**23:((3,1),(7,1)),10**24:((7,1),(17,1))}
EXPECTED={
(1,10**22):(518001,98566055,47730042,"6fac593f9542b0249f6da0209e38788030c5f7571da7741343ee29152e156635"),
(10**22,10**23):(925326,114462485,55507079,"01d97c742620db43921a3363d39e38cc908e82e6fb080612306d4fdf744af5f0"),
(10**23,4*10**23):(1163617,125687210,60975194,"2095264213b0cb89fdba6b7c92572960eec32731edda8dba2becebba8be09e41"),
(4*10**23,10**24):(1262537,121444336,58931144,"b2106911f8949b9a4ab98177bd6ff5e089ece6bf411079910074a7aecac16e8f")}

def bounds(L,H):
 for b,sign in ((L,-1),(H,1)):
  if b==1 and sign==-1:continue
  if b not in CROSS:continue
  (p,v)=CROSS[b][sign>0];N=b+sign
  assert p>=2 and all(p%d for d in range(2,math.isqrt(p)+1))
  assert v in (1,2) and N%p**v==0 and N%p**(v+1)!=0
  print('crossing',b,sign,p,v,N%p**(v+1),flush=True)
# Include 2 via the separate explicit mod-eight test.
PRIMES=(3,5,7,11,13,17,19,23,29,31,37,41)
def cr(n):
 if n<2:return n
 g=1<<((n.bit_length()+2)//3)
 while True:
  v=(2*g+n//(g*g))//3
  if v>=g:return g
  g=v
def squarefree(n):
 f=bytearray([1])*(n+1);f[0]=0
 for a in range(2,math.isqrt(n)+1):
  j=a*a;f[j::j]=bytes((n-j)//j+1)
 return [a for a in range(1,n+1) if f[a]]
def groups(L,H):
 B=squarefree(math.isqrt(math.isqrt(H)))
 lo,hi=1,1<<((H.bit_length()+4)//5)
 while lo<hi:
  m=(lo+hi+1)//2
  if m**5<=H:lo=m
  else:hi=m-1
 C=squarefree(lo)
 for c in C:
  c5=c**5
  if c5>H:break
  bmax=math.isqrt(math.isqrt(H//c5))
  for b in B:
   if b>bmax:break
   if math.gcd(b,c)!=1:continue
   q=b**4*c5
   a=cr((L-1)//q)+1
   z=cr(H//q)
   if a<=z:yield q,a,z
def mul64(x,y):
 """Return exact high/low of uint64-by-uint64 for ndarray x and scalar/array y."""
 u=x&MASK32;v=x>>np.uint64(32)
 w=y&MASK32;t=y>>np.uint64(32)
 r=u*w
 z=v*w+(r>>np.uint64(32))
 a=(z&MASK32)+u*t
 return v*t+(z>>np.uint64(32))+(a>>np.uint64(32)),(a<<np.uint64(32))|(r&MASK32)
def limb_cube_mult(a,z,q):
 x=np.arange(a,z+1,dtype=np.uint64)
 hi,lo=mul64(x*x,x)
 upper,lower=mul64(lo,np.uint64(q&MASK))
 upper=upper+hi*np.uint64(q&MASK)+lo*np.uint64(q>>64)
 # Boundary invariant distinguishes exact Euclidean roots from off-by-one.
 for j in (0,len(x)-1):
  y=int(x[j])**3*q
  assert (int(upper[j])<<64)|int(lower[j])==y
 return upper,lower
def encode(values):
 hi=np.fromiter((x>>64 for x in values),dtype=np.uint64,count=len(values))
 lo=np.fromiter((x&MASK for x in values),dtype=np.uint64,count=len(values))
 return hi,lo
def filter_wheel(hi,lo):
 c=lo&np.uint64(7)
 assert not np.any((c&1==0)&(c!=0)), 'generated even 3-full violated mod8'
 positive=(c==0)|(c==7)
 negative=(c==0)|(c==1)
 for p in PRIMES:
  take=positive|negative
  if not np.any(take):return np.empty(0,DT)
  if not np.all(take):
   hi=hi[take];lo=lo[take];positive=positive[take];negative=negative[take]
  m=p**3
  r=(((hi%m)*pow(2,64,m))+(lo%m))%m
  positive&=((r%p!=p-1)|(r==m-1))
  negative&=((r%p!=1)|(r==1))
 take=positive|negative
 out=np.empty(int(take.sum()),DT)
 out['hi']=hi[take];out['lo']=lo[take]
 return out
def neighbors(S):
 if len(S)<2:return []
 lo,hi=S['lo'],S['hi']
 matches=[]
 for a in range(0,len(S)-1,1<<20):
  b=min(len(S)-1,a+(1<<20))
  x=lo[a:b];y=lo[a+1:b+1];u=hi[a:b];v=hi[a+1:b+1]
  assert not np.any((u==v)&(x==y)), 'canonical encoding should give no duplicates'
  keep=((u==v)&(x!=MASK)&(y==x+np.uint64(1)))|((v==u+np.uint64(1))&(x==MASK)&(y==0))
  for j in np.flatnonzero(keep):
   w=(int(u[j])<<64)|int(x[j]);matches.append((w,w+1))
 return matches
def check_small():
 B=50000
 out=set()
 for q,a,z in groups(1,B):
  for d in range(a,z+1):out.add(q*d**3)
 ref=set()
 for x in range(1,B+1):
  y=x;ok=True;p=2
  while p*p<=y:
   e=0
   while y%p==0:y//=p;e+=1
   if e in (1,2):ok=False;break
   p+=1
  if ok and y==1:ref.add(x)
 assert out==ref
 def yes(y):
  return y>0 and y%8 in (0,1,7) and all(y%p or y%(p**3)==0 for p in PRIMES)
 A=filter_wheel(*encode(sorted(ref)))
 keep=[x for x in sorted(ref) if (x%8==0 and (yes(x+1) or yes(x-1))) or (x%8==1 and yes(x-1)) or (x%8==7 and yes(x+1))]
 # 1 survives the modular test for companion 0 but 0 is not in the search.
 assert [int(x) for x in A['lo'] if x!=1]==[x for x in keep if x!=1]
 x=np.array([(1,MASK-1),(1,MASK),(2,0),(2,2)],dtype=DT)
 assert neighbors(x)==[((2<<64)-2,(2<<64)-1),((2<<64)-1,2<<64)]
 for q,a,z in [(5,1,100),(1<<67,1,9),((1<<64)+17,100001,100103),(6,20000001,20000091)]:
  x,y=limb_cube_mult(a,z,q)
  assert np.array_equal(x,encode([q*d**3 for d in range(a,z+1)])[0])
  assert np.array_equal(y,encode([q*d**3 for d in range(a,z+1)])[1])
 print('small control',B,len(ref),len(A),flush=True)
def run(L,H):
 assert 1<=L<=H<=10**24   # max cube root ≤10^8, whose square is exact uint64
 start=time.monotonic();stats=0;regions=0;chunks=[];scalars=[]
 for q,a,z in groups(L,H):
  stats+=z-a+1;regions+=1
  if z-a<2048:
   scalars.extend(q*d**3 for d in range(a,z+1))
   if len(scalars)>=1<<19:
    chunks.append(filter_wheel(*encode(scalars)));scalars.clear()
  else:
   for b in range(a,z+1,1<<20):chunks.append(filter_wheel(*limb_cube_mult(b,min(z,b+(1<<20)-1),q)))
  if regions%100000==0:
   print('progress',regions,stats,round(time.monotonic()-start,2),flush=True)
 if scalars:chunks.append(filter_wheel(*encode(scalars)));scalars.clear()
 print('generated',L,H,regions,stats,len(chunks),sum(len(c) for c in chunks),round(time.monotonic()-start,2),flush=True)
 A=np.concatenate(chunks);del chunks
 A.sort(order=['hi','lo'],kind='quicksort')
 hits=neighbors(A)
 digest=hashlib.sha256(memoryview(A).cast('B')).hexdigest()
 if (L,H) in EXPECTED:
  assert EXPECTED[L,H]==(regions,stats,len(A),digest) and not hits
 bounds(L,H)
 print('ANSWER',L,H,regions,stats,len(A),digest,hits,round(time.monotonic()-start,2),
       'peak_rss_KiB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,flush=True)
if __name__=='__main__':
 p=argparse.ArgumentParser()
 p.add_argument('lo',type=int,nargs='?',default=1)
 p.add_argument('hi',type=int,nargs='?',default=1000000)
 p.add_argument('--full',action='store_true',help='replay the four certified overlapping intervals')
 a=p.parse_args()
 check_small()
 if a.full:
  for L,H in EXPECTED:run(L,H)
 else:run(a.lo,a.hi)
