#!/usr/bin/env python3
from functools import cache
from itertools import product
from pathlib import Path
import sys
L=(0,2,1,3);R=(0,3,1,2);T=(0,1,3,2)

@cache
def shapes(Q):
 if len(Q)==1:return (Q[0],)
 n=len(Q);out=[]
 for m in range(1,(1<<n)-1,2):
  a=tuple(q for i,q in enumerate(Q) if m>>i&1)
  b=tuple(q for i,q in enumerate(Q) if not(m>>i&1))
  out.extend(product(shapes(a),shapes(b)))
 return tuple(out)

@cache
def colors(q):
 if isinstance(q,int):return frozenset(tuple(int(j==q) for j in range(5)) for _ in range(1))
 a,b=q
 Z={tuple(L[u]^R[v] for u,v in zip(x,y)) for x,y in product(colors(a),colors(b))}
 return frozenset(Z|{tuple(T[u] for u in x) for x in Z})

def code(A):
 n=0
 for q in A:
  hi=sum((u>>1)<<i for i,u in enumerate(q[:4]))
  lo=sum((u&1)<<i for i,u in enumerate(q[:4]))
  n|=1<<(hi*16+lo)
 return n

def main():
 S=shapes(tuple(range(5)))
 result={code(colors(q)) for q in S}
 assert len(S)==len(result)==105
 assert all(x.bit_count()==16 for x in result)
 cpp={sum(int(w,16)<<(64*i) for i,w in enumerate(s.split())) for s in Path(sys.argv[1]).read_text().splitlines()}
 assert cpp==result
 print('literal generated five-leaf profiles equal full cardinal-16 catalogue slice:',len(result))
if __name__=='__main__':main()
