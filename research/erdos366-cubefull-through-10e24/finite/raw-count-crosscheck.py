#!/usr/bin/env python3
"""Independent raw count only; does not rerun the wheel or adjacency pass."""
import math
from bisect import bisect_right
H=10**24
bounds=(1,10**22,10**23,4*10**23,H)
n=math.isqrt(math.isqrt(H));cmax=1
lo,hi=1,100000
while lo<hi:
 m=(lo+hi+1)//2
 if m**5<=H:lo=m
 else:hi=m-1
cmax=lo
f=bytearray([1])*(n+1);f[0]=0
for p in range(2,math.isqrt(n)+1):
 if any(p%d==0 for d in range(2,math.isqrt(p)+1)):continue
 v=p*p;f[v::v]=bytes((n-v)//v+1)
CB=[(c**5,c) for c in range(1,cmax+1) if f[c]]
CP=[p for p,c in CB]
def R(u):
 if u<2:return u
 a=int(float(u)**(1/3))
 while (a+1)**3<=u:a+=1
 while a**3>u:a-=1
 assert a**3<=u<(a+1)**3
 return a
g=[0]*4;c=[0]*4
for b in range(1,n+1):
 if not f[b]:continue
 z=b**4
 for j in range(bisect_right(CP,H//z)):
  v,w=CB[j]
  if math.gcd(b,w)>1:continue
  q=z*v
  for i in range(4):
   l,h=bounds[i:i+2]
   if q>h:continue
   k=R(h//q)-R((l-1)//q)
   if k:g[i]+=1;c[i]+=k
assert g==[518001,925326,1163617,1262537]
assert c==[98566055,114462485,125687210,121444336]
assert sum(c)-3==460160083
print("RAW-COUNT-ALTERNATE-PASS",g,c,sum(c)-3)
