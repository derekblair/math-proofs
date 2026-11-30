#!/usr/bin/env python3
from functools import reduce
from operator import xor
from itertools import product
from pathlib import Path
import sys

LEFT=(0,2,1,3)
RIGHT=(0,3,1,2)
TAU=(0,1,3,2)
CAPS=[[]]+[[(u,v)] for u in range(5) for v in range(5) if abs(u-v)<=1]+[[(u,u+1),(u+1,u)] for u in range(4)]

def cut(a,b):
 return {(min(4,u+x,1+v+y),min(4,v+y,1+u+x)) for (u,v),(x,y) in product(a,b)}

def mask(f):
 return sum(1<<i for i in f)

def full_line(profile):
 buckets={}
 for w in profile:buckets.setdefault(tuple(x>>1 for x in w),set()).add(w)
 return set().union(*(b for b in buckets.values() if len(b)==16))

def decode(words,omit):
 out=set()
 for i,w in enumerate(words):
  while w:
   bit=(w&-w).bit_length()-1; w&=w-1
   j=64*i+bit
   p,v=divmod(j,16)
   a=[2*((p>>k)&1)+((v>>k)&1) for k in range(4)]
   a.append(1^reduce(xor,a));a.insert(omit,0);out.add(tuple(a))
 return out

def combine(v,t,second=True):
 X={tuple(LEFT[x]^RIGHT[y] for x,y in zip(a,b)) for a,b in product(v,t)}
 return X|{tuple(TAU[x] for x in a) for a in X} if second else X

def remap(m,omit):
 out=0;j=0
 for i in range(6):
  if i!=omit:out|=((m>>i)&1)<<j;j+=1
 return out

def get(c,m,om):
 m=remap(m,om)
 return CAPS[c[m]] if m<16 else [(y,x) for x,y in CAPS[c[31^m]]]

def proj(w,x):return tuple(c&1 for c in w[:5]),w[x]>>1

def read(path,reverse):
 ans=[]
 for s in Path(path).read_text().splitlines():
  w=list(map(lambda x:int(x,16),s.split()))
  v,t=decode(w[:4],0),decode(w[4:8],1)
  vline=full_line(v)
  assert vline
  anchor=combine(vline,t,False);strict=combine(vline,t);full=combine(v,t)
  c=[cut(get(w[8:24],m,0),get(w[24:40],m,1)) for m in range(64)]
  def swap(a):return (a[1],a[0],*a[2:])
  if reverse:
   anchor,strict,full=[{swap(w) for w in a} for a in (anchor,strict,full)]
   c=[c[m^(3*((m^(m>>1))&1))] for m in range(64)]
  ans.append((anchor,strict,full,c))
 return ans

def main():
 A=read(sys.argv[1],False);B=read(sys.argv[2],True)
 assert (len(A),len(B))==(168,3)
 n=0
 for (a,s,f,c),(b,t,g,d) in product(A,B):
  if not all(any(x+u>=4 and y+v>=4 for (x,y),(u,v) in product(c[m],d[m])) for m in range(1,32)):continue
  assert not s&t
  assert f&g
  assert ({proj(z,0) for z in a}&{proj(z,0) for z in g}) or ({proj(z,1) for z in b}&{proj(z,1) for z in f})
  assert (s&g) or (t&f)
  n+=1
 assert n==504
 print('independent strict-line failures recovered by six-bit route and true physical intersection:',n)
if __name__=='__main__':main()
