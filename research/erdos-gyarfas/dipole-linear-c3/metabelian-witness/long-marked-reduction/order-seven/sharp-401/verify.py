"""Literal sharpness witness; no table from theorem proof or search used."""
from math import isqrt
p=401
assert p>2 and all(p%d for d in range(2,isqrt(p)+1))
jumps=(0,1,5)
lamps=((0,)*7,(0,0,0,0,0,0,355),(208,331,0,173,44,168,295))
def step(s,r,x,j):
 if s==0:
  return 1,(r+jumps[j])%7,(x+lamps[j][r])%p
 r=(r-jumps[j])%7
 return 0,r,(x-lamps[j][r])%p
hf=[]
for r in range(7):
 s=0;v=r;x=0
 for j in (0,1,2,0,1,2):
  s,v,x=step(s,v,x,j)
 assert s==0 and v==r
 hf.append(x)
assert hf==[133,278,285,228,129,277,274]
# Direct enumeration on base residues with modular voltages; this runs through
# every cyclically reduced colored word through every left base vertex.
for L in (4,8,16):
 base=zero=0
 def dfs(s,r,v,last,first,k):
  global base,zero
  if k==0:
   if r==start and s==0 and first!=last:
    base+=1;zero+=(v==0)
   return
  for j in range(3):
   if j==last:continue
   if k==1 and j==first:continue
   dfs(*step(s,r,v,j),j,first if first>=0 else j,k-1)
 for start in range(7):
  dfs(0,start,0,-1,-1,L)
 assert zero==0
 print('PASS',L,'base traces',base,'with zero voltage',zero)
wt='02101020120101012012101021020121'
u=(0,0,0)
V=[u]
for j in wt:V.append(step(*V[-1],int(j)))
assert len(V)==33 and V[-1]==u and len(set(V[:-1]))==32
print('PASS concrete C32, same-quotient commutator voltages, and prime fiber',p)
