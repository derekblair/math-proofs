"""Standalone five-level strip replay; reconstruct signed suffix exponents."""
from pathlib import Path
from itertools import combinations
from collections import Counter
import json
from functools import lru_cache
from sympy.polys.domains import ZZ
from sympy.polys.matrices import DomainMatrix
from sympy.polys.matrices.normalforms import hermite_normal_form
here=Path(__file__).resolve().parent
tapes=json.loads((here/'tapes.json').read_text())
assert len(tapes)==3930

def fmt(d):return tuple(sorted((k,int(v)) for k,v in d.items() if v))
def minus(a,b):
 d=Counter(dict(a)); d.subtract(dict(b)); return fmt(d)
def shift(a,h):return tuple(((i,e+h),c) for (i,e),c in a)
def ksum(a,j):
 d=Counter()
 for k,c in a:d[k[0],0]+=c
 return fmt(d)

def walk(start,w):
 assert type(start) is list and len(start)==2
 r,mark=start; assert r in range(5) and mark==0
 assert all(c in (0,1,2) for c in w)
 assert all(c!=d for c,d in zip(w,w[1:]+w[:1]))
 P=[(0,r,0)]; inputs=[]
 for c in w:
  s,r,E=P[-1]
  h=1-2*s
  q=r+h*(0,1,-1)[c]
  assert q in range(5)  # no wrap
  if c==2:
   # Signed local lamp with the total power measured at insertion.
   E+=h
   if s==0:inputs.append((len(P),r,E,1))
   else:inputs.append((len(P),q,E+1,-1))
  P.append((1-s,q,E))
 assert P[0][:2]==P[-1][:2]
 Q=[]
 for i,(s,r,E) in enumerate(P):
  C=Counter()
  for j,k,v,h in inputs:
   if j<=i:C[k,E-v]+=h
  Q.append((s,r,E,fmt(C)))
 return Q

@lru_cache(maxsize=30000)
def basis(rows):
 coords=sorted({k for a in rows for k,v in a})
 if not coords:return ()
 d=[dict(a) for a in rows]
 X=[[u.get(k,0) for u in d] for k in coords]
 M=DomainMatrix(X,(len(coords),len(rows)),ZZ)
 return tuple(tuple((k,int(v)) for k,v in zip(coords,r) if v)
              for r in hermite_normal_form(M).transpose().to_list())
def remainder(B,w):
 m=dict(w)
 for a in reversed(B):
  k,c=a[-1]; q=m.get(k,0)//c
  if q:
   for v,h in a:m[v]=m.get(v,0)-q*h
 return fmt(m)

def sat2(rows):
 H=basis(rows)
 while H:
  cols=sorted({k for a in H for k,v in a});ix={k:j for j,k in enumerate(cols)}
  P={}
  for j,R in enumerate(H):
   x=sum((1<<ix[k]) for k,v in R if v%2)
   w=1<<j
   while x and x.bit_length() in P:
    y,z=P[x.bit_length()];x^=y;w^=z
   if x:
    P[x.bit_length()]=x,w
    continue
   D=Counter()
   for i,r in enumerate(H):
    if w>>i&1:D.update(dict(r))
   assert all(v%2==0 for v in D.values())
   new=basis(H+(fmt({k:v//2 for k,v in D.items()}),))
   assert new!=H
   H=new
   break
  else:return H
 return H

seen={}
count=Counter()
depth=0
maxkey=0
def visit(i,H,d):
 global depth,maxkey
 if i in seen:
  assert seen[i]==H
  return
 assert type(i) is int and i in range(len(tapes))
 seen[i]=H
 depth=max(depth,d)
 row=tapes[i]
 if row[0]=='fixed':
  _,st,w=row
  A=walk(st,w)
  assert len(w) in (4,8) and abs(A[-1][2])==1
  assert len({x[:2] for x in A[:-1]})==len(w)
  B=basis(tuple(ksum(a,0) for a in H))
  assert not remainder(B,ksum(A[-1][-1],0))
  count['fixed'+str(len(w))]+=1
  return
 st,w,ch=row
 A=walk(st,w)
 assert len(w) in (4,8,16,32)
 assert not remainder(H,A[-1][-1])
 C=set()
 for a,b in combinations(A[:-1],2):
  if a[:2]==b[:2]:
   z=minus(a[-1],b[-1]);assert z
   if z[0][1]<0:z=tuple((k,-c) for k,c in z)
   C.add(z)
 C=sorted(C)
 assert len(C)==len(ch) and all(remainder(H,y) for y in C)
 count['literal'+str(len(w))]+=1
 for r,k in zip(C,ch):
  z=remainder(H,r)
  K=sat2(H+tuple(shift(z,y) for y in (0,-1,1,-2,2)))
  assert K!=H
  visit(k,K,d+1)
 if H:maxkey=max(maxkey,max(abs(k[1]) for R in H for k,v in R))
visit(0,(),0)
assert len(seen)==len(tapes)
assert count['fixed4']+count['fixed8']==3136
assert count['literal8']==156 and count['literal16']==464 and count['literal32']==174
print('PASS five-level unwrapped strip, all',len(seen),'nodes;',dict(sorted(count.items())))
print('PASS max first-visit depth',depth,'max absolute retained Laurent exponent',maxkey)
