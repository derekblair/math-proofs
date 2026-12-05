from fractions import Fraction as F
from math import comb
from heapq import heappush,heappop
h=F(17,200)
def pref(weight, tangents):
 c=s=0
 for z in range(weight//200+1):
  k=(weight-200*z)//17
  count=comb(k+tangents,tangents)
  m=tangents*comb(k+tangents,tangents+1)
  c+=count
  s+=200*z*count+17*m
 return c,s
def lowest(n,t):
 lo,hi=-1,1
 while pref(hi,t)[0]<n:hi*=2
 while hi-lo>1:
  k=(lo+hi)//2
  if pref(k,t)[0]>=n:hi=k
  else:lo=k
 c,s=pref(hi,t)
 return F(s-(c-n)*hi,200)
for t in [1,2]:
 heap=[(0,(0,)*(t+1))];seen={heap[0][1]};s=0
 for n in range(1,301):
  w,v=heappop(heap);s+=w
  for i in range(t+1):
   u=tuple(x+(i==j) for j,x in enumerate(v))
   if u in seen:continue
   seen.add(u);heappush(heap,(w+(17 if i<t else 200),u))
  assert F(s,200)==lowest(n,t)
for T in [64,128,256,512]:
 for label,t,r,rate in [('outer',2,(T+1)**3,F(51,200)),('surface',1,(T+1)**2,F(13,50))]:
  s=lowest(r,t)
  print(label,T,s,'excess',s-T*rate*r,'mean fraction',float(s/(r*T)))
  if T==256:assert s>T*rate*r

for t in [1,2]:
 assert pref(255*200,t)[0]>=65**3
 assert F(3201)*h>258
print('fixed M 256, cutoff 3200, absolute jet precision N^-520')

def nearprefix(weight):
 count=mass=0
 for e in range(weight//998+1):
  a=(weight-998*e)//83+1
  count+=a
  mass+=998*e*a+83*a*(a-1)//2
 return count,mass
r=65**2;lo,hi=-1,255000
while hi-lo>1:
 m=(hi+lo)//2
 if nearprefix(m)[0]>=r:hi=m
 else:lo=m
n,s=nearprefix(hi);w=F(s-(n-r)*hi,1000)
assert w>64*r*F(13,50)
assert F(83,1000)*3201>258
print('near transverse weights',w,'excess',w-64*r*F(13,50),'total cutoff suffices')
