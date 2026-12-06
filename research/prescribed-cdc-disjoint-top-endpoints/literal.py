#!/usr/bin/env python3
from ast import literal_eval
from functools import cache
from itertools import product
import sys
L=(0,2,1,3);R=(0,3,1,2)
@cache
def f(T):
 if isinstance(T,int):return frozenset([tuple(int(i==T) for i in range(6))])
 X,Y=map(f,T)
 return frozenset(tuple(a[x]^b[y] for x,y in zip(p,q)) for p,q in product(X,Y) for a,b in ((L,R),(R,L)))
def place(T):
 if isinstance(T,int):return {T}
 return set.union(*(place(t) for t in T))
count=0
for row,line in zip(open(sys.argv[1]),open(sys.argv[2])):
 k,n,o,*data=row.split();tree=literal_eval(line);x,y=map(place,tree)
 assert len(x)==int(k) and not x&y and len(x|y)==6
 values=f(tree);assert len(values)==int(n)==2*len(f(tree[0]))*len(f(tree[1]))
 bits=[0]*16
 for v in values:
  a=sum((u>>1)<<i for i,u in enumerate(v[:5]))
  b=sum((u&1)<<i for i,u in enumerate(v[:5]))
  w=32*a+b
  bits[w//64]|=1<<(w%64)
 assert bits==[int(w,16) for w in data]
 count+=1
assert count==354
print('all 354 disjoint-top templates independently reconstructed from literal physical six-label trees')
