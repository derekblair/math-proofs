from fractions import Fraction as F
from heapq import heappop,heappush
def least_weight(required, scan):
 if not required:return 0
 lo,hi=-1,1
 while scan(hi)[0]<required:hi*=2
 while hi-lo>1:
  mid=(lo+hi)//2
  if scan(mid)[0]<required:lo=mid
  else:hi=mid
 n,total=scan(hi);return total-(n-required)*hi
def stats(T,h):
 r=(T+1)**2;k=3*T//25
 cap=r-(T-3*k+1)*(T-4*k+1)
 step,D=h.numerator,h.denominator
 def prefix(w,lo=0,hi=10**9):
  n=s=0
  for v in range(lo,min(hi,w//D+1)):
   m=(w-D*v)//step+1
   n+=m;s+=D*v*m+step*(m-1)*m//2
  return n,s
 low=lambda w:prefix(w,hi=k)
 low_weight=least_weight(cap,low)
 def include(w):
  n,s=low(w)
  if n>cap:n,s=cap,low_weight
  m,y=prefix(w,lo=k)
  return n+m,s+y
 s=least_weight(r,include)
 if T<100:
  heap=[(0,0,0)];n=y=used=0
  while n<r:
   mass,u,v=heappop(heap)
   heappush(heap,(mass+step,u+1,v))
   if u==0:heappush(heap,(mass+D,0,v+1))
   if v<k:
    if used==cap:continue
    used+=1
   n+=1;y+=mass
  assert s==y
 return F(s,D),r,k,cap
for h,S in [(F(123,4000),F(33273,100000)),(F(77,2500),F(16649,50000)),(F(309,10000),F(16673,50000))]:
 for T in (12,16,32,64):stats(T,h)
 T=10000;w,r,k,cap=stats(T,h);margin=w-r*T*S/2;assert margin>0
 print(h,S,k,cap,'exact ceiling',2*w/(r*T),'strict margin',margin)
