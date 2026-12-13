"""Exact finite check of both moments and the private-chain argument."""
from itertools import product
def run():
 tested=0;draws=0
 for family in range(1,128):
  F=tuple(i for i in range(1,8) if family>>(i-1)&1)
  if any(x|y not in F for x in F for y in F):continue
  h={}
  for x in sorted(F,key=int.bit_count):
   h[x]=max([v+1 for y,v in h.items() if x&y==y]+[1])
  H=max(h.values())
  n=len(F);K=[1<<i for i in range(3) if 2*sum(bool(x>>i&1) for x in F)==n]
  C=len(K)
  co=[sum(bool(x&a and x&b) for x in F) for a in K for b in K if a!=b]
  for r in range(1,5):
   ze=zz=s=0
   for row in product(F,repeat=r):
    Z=[sum(bool(x&a) and sum(bool(y&a) for y in row)==1 for a in K) for x in row]
    assert sum(bool(z) for z in Z)<=H
    z=Z[0];ze+=z;zz+=z*z;s+=bool(z);draws+=1
   assert ze*(2**r)==C*n**r
   assert zz*(2**r)==C*n**r+2**r*sum(p**r for p in co)
   assert ze*ze<=s*zz and r*s<=H*n**r
   tested+=1
 print(tested,'family/draw moments and',draws,'exact sampled tuples')
if __name__=='__main__':run()
