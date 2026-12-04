#!/usr/bin/env python3
"""Exact rational Farkas replay of the deterministic cubefull work dispatcher.
SciPy/HiGHS proposes separating multipliers only. No floating result ever
prunes a region unless the strict certificate is independently checked with
Fraction. Failure to find a certificate only forces subdivisions or failure.
Run: OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 deterministic_dispatch.py [threshold]
"""
from fractions import Fraction as F

from functools import lru_cache
from itertools import product
from sys import argv
from collections import Counter
import gzip
import json
import os
tape_in=os.environ.get("CUBEFULL_CERT_READ")
tape_out=os.environ.get("CUBEFULL_CERT_WRITE")
if tape_in:
 with gzip.open(tape_in,"rt",encoding="ascii") as f:
  recorded=[json.loads(line) for line in f]
 witnesses={i:ys for i,ys in recorded}
 assert len(recorded)==len(witnesses)
else:
 import numpy as np
 from scipy.optimize import linprog
 witnesses={}


R=F(argv[1]) if len(argv)>1 else F(1159,5000)
ZERO=(F(0),)*7
def C(n):return ZERO[:6]+(F(n),)
def V(i):return tuple(F(j==i) for j in range(7))
def add(*ss):return tuple(sum(v) for v in zip(*ss))
def mul(k,s):return tuple(k*x for x in s)
def sub(s,t):return add(s,mul(-1,t))
def ge(s,n):return sub(C(n),s) # row <= 0
X=[V(i) for i in range(6)]
a,b,c=[add(X[i],X[i+3]) for i in range(3)]
m=add(a,b,c);k=add(b,c)
W=[add(*[mul(j+3,X[i+j]) for j in range(3)]) for i in (0,3)]
M=[add(*X[i:i+3]) for i in (0,3)]
BASE=tuple([add(w,C(-1)) for w in W]+[ge(v,R) for v in [*M,k,mul(F(1,3),add(m,mul(2,b))),mul(F(1,3),add(m,mul(2,c)))]])
stats=Counter();mx=0
@lru_cache(maxsize=100000)
def arr(row):return [float(v) for v in row]
def inf(rows):
 i=stats['lp']; stats['lp']+=1
 if tape_in:
  if i not in witnesses: return False
  ys=witnesses.pop(i)
  assert ys and len({j for j,n,d in ys})==len(ys)
  assert all(0<=j<len(rows) and n>0 and d>0 for j,n,d in ys)
  total=add(*(mul(F(n,d),rows[j]) for j,n,d in ys))
  strict=sum(min(0,x) for x in total[:6])+total[6]
  assert strict>0,(i,strict)
  stats['exact infeasible']+=1
  return True
 Flt=np.asarray([arr(r) for r in rows])
 A=np.concatenate((Flt[:,:6],-np.ones((len(rows),1))),axis=1)
 out=linprog([0]*6+[1],A_ub=A,b_ub=-Flt[:,6],bounds=[(0,1)]*6+[(None,None)],method='highs')
 assert out.success,out.message
 if out.fun<1e-8:
  return False
 y=[max(F(0),F(float(-v)).limit_denominator(10**8)) for v in out.ineqlin.marginals]
 total=add(*(mul(v,r) for v,r in zip(y,rows) if v))
 strict=sum(min(0,x) for x in total[:6])+total[6]
 if strict<=0:
  return False
 stats['exact infeasible']+=1
 if tape_out: witnesses[i]=[(j,yj.numerator,yj.denominator) for j,yj in enumerate(y) if yj]
 return True
ABCS=(a,b,c)
def h_upper(v,g,A,G):
 # Either McCormick upper plane is valid on this closed rectangle.
 u0,v0=A;w0,x0=G
 U=add(mul(u0,g),mul(x0,v),C(-u0*x0))
 V=add(mul(v0,g),mul(w0,v),C(-v0*w0))
 return mul(F(9,8),U if v0-u0>=x0-w0 else V)
def opts2(p,q,h):
 P,Q=p-3,q-3
 v,g=ABCS[P],ABCS[Q];f=ABCS[3-P-Q]
 ell=[mul(F(1,2),sub(v,h)),sub(X[P],h),sub(X[P+3],h)]
 tau=[mul(F(1,2),sub(g,h)),sub(X[Q],h),sub(X[Q+3],h)]
 common=add(f,h)
 numerator=add(mul(p,sub(v,h)),mul(q,sub(g,h)))
 out=[(ge(common,R),)]
 dlow=min(2*(p+q),p+q+3*min(p,q))
 out.append((ge(add(common,mul(F(1,2*dlow),numerator)),R),))
 for l,t in product(ell,tau):
  out.append((ge(add(common,mul(F(1,2*p*q),add(mul(p,l),mul(q,t)))),R),))
 for J in (1,2,3):
  d=p+q+(J-1)*min(p,q)
  lift=ge(add(common,mul(F(1,2*d),numerator)),R)
  farey=(ge(add(common,v),R+F(1,2*J+1)),ge(add(common,g),R+F(1,2*J+1)))
  out.append((*farey,lift))
 return list(dict.fromkeys(out))
def modular_branches(i,j):
 u,v=X[i],X[3+j]
 return ((ge(sub(sub(m,u),v),R),),
         (ge(add(m,mul(-1,W[0]),mul(i+2,u)),R),ge(add(m,mul(-1,W[1]),mul(j+2,v)),R)))
def cover_others(rows, pairs, n=0):
 if n==len(pairs):return False
 for addrows in modular_branches(*pairs[n]):
  enlarged=rows+addrows
  if not inf(enlarged) and not cover_others(enlarged,pairs,n+1):
   return False
 return True
def cover_orientations(rows, opts, pairs, n=0):
 if n==len(opts):return cover_others(rows,pairs)
 for candidate in opts[n]:
  enlarged=rows+candidate
  if not inf(enlarged) and not cover_orientations(enlarged,opts,pairs,n+1):
   return False
 return True
def recurse(base,ranges,pairs,depth=0):
 global mx
 mx=max(mx,depth);stats['nodes']+=1
 if stats['nodes']%100==0:print('progress',R,stats,'depth',mx,flush=True)
 bounded=base+tuple(v for t,(L,H) in zip((a,b,c),ranges) for v in (ge(t,L),sub(t,C(H))))
 if inf(bounded):return True
 options=[]
 for p,q in ((3,4),(3,5),(4,5)):
  P,Q=p-3,q-3
  bound=h_upper(ABCS[P],ABCS[Q],ranges[P],ranges[Q])
  listpq=opts2(p,q,bound)
  active=[row for row in listpq if not inf(bounded+row)]
  if not active:return True
  options.append(active)
 options.sort(key=len)
 if len(options[0])*len(options[1])*len(options[2]) <= 150 and cover_orientations(bounded,options,pairs):return True
 if depth>=40:
  print('UNRESOLVED',ranges,base,flush=True);return False
 idx=max(range(3),key=lambda i:ranges[i][1]-ranges[i][0])
 L,H=ranges[idx];B=(L+H)/2
 return all(recurse(base,ranges[:idx]+(cell,)+ranges[idx+1:],pairs,depth+1) for cell in ((L,B),(B,H)))
if __name__=='__main__':
 for i,j in product(range(3),repeat=2):
  if i>j:continue # symmetric endpoints
  u,v=X[i],X[3+j]
  largest=tuple(sub(w,u) for w in X[:3] if w!=u)+tuple(sub(w,v) for w in X[3:] if w!=v)
  rest=tuple((h,k) for h,k in product(range(3),repeat=2) if (h,k)!=(i,j))
  for branch in modular_branches(i,j):
   ok=recurse(BASE+largest+branch,((F(0),F(2,3)),(F(0),F(1,2)),(F(0),F(2,5))),rest)
   print('case',i,j,len(branch),ok,stats,'depth',mx,flush=True)
   assert ok
 print('EXACT CERTIFIED',R,stats,'max depth',mx,flush=True)


if __name__=="__main__":
 if tape_in:
  assert not witnesses,"unused witness entries"
 if tape_out:
  with gzip.GzipFile(tape_out,mode="wb",mtime=0) as f:
   for i,q in sorted(witnesses.items()):
    f.write((json.dumps([i,q],separators=(",",":"))+"\n").encode("ascii"))
