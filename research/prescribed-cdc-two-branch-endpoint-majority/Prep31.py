#!/usr/bin/env python3
import sys
f4,f5=sys.argv[1:3]
cap=[0,31,31,31,31,31]
def unpack(index,r):
 p,v=divmod(index,1<<r)
 p|=(p.bit_count()%2)<<r;v|=(1-v.bit_count()%2)<<r
 return p,v
def compress(F,k):
 S=0
 for p,v in F:S|=p|v
 a=[i for i in range(k) if (S>>i)&1]
 def re(v):return sum((v>>i&1)<<j for j,i in enumerate(a))
 return len(a),[(re(p),re(v)) for p,v in F]
for row in open(f4):
 z=int(row.split()[0],16)
 k,F=compress([unpack(i,3) for i in range(64) if z>>i&1],4)
 if len(F)<=cap[k]:print(k,len(F),*(32*p+v for p,v in F))
for row in open(f5):
 s,n,o,*w=row.split()
 if int(s)!=31:continue
 F=[]
 for j,z in enumerate(w):
  z=int(z,16)
  F.extend(unpack(j*64+i,4) for i in range(64) if z>>i&1)
 assert len(F)==int(n)<=64
 if len(F)>31:continue
 print(5,len(F),*(32*p+v for p,v in F))
