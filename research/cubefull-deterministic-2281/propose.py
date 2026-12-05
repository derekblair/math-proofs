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
import gzip,json
tape=[]
import numpy as np
from scipy.optimize import linprog

R=F(argv[1]) if len(argv)>1 else F(2299,10000)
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
 tape.append(None)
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
 tape[i]=[(j,v.numerator,v.denominator) for j,v in enumerate(y) if v]
 stats['exact infeasible']+=1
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
 lift22=ge(add(common,mul(F(1,4*(p+q)),numerator)),R)
 out.append((ge(add(common,v),R+F(1,7)),ge(add(common,g),R+F(1,7)),lift22))
 dlow=min(2*(p+q)+min(p,q),p+q+3*min(p,q))
 out.append((ge(add(common,mul(F(1,2*dlow),numerator)),R),))
 def high_cost(l,t,d):
  return ge(add(common,mul(F(1,d),add(mul(p,l),mul(q,t)))),R)
 d=2*p*q
 if p==3 and q==4:
  u=sub(X[0],X[3])
  vguard=sub(X[4],X[1])
  delta=F(1,100)
  plus=(ge(u,delta),ge(vguard,delta))
  minus=(ge(mul(-1,u),delta),ge(mul(-1,vguard),delta))
  forb_plus=(ge(mul(-1,u),-delta),ge(mul(-1,vguard),-delta))
  forb_minus=(ge(u,-delta),ge(vguard,-delta))
  # Nonminimal shapes use the global d >= 27 without sign guards.
  for l,t in product(ell,tau):
   out.append((high_cost(l,t,d+min(p,q)),))
   for g1,g2 in product(forb_plus,forb_minus):
    out.append((g1,g2,high_cost(l,t,d)))
  # Minimal, nonexceptional contact at most 21; covers either sign region.
  kappa=F(min(p,q),d)
  ell2=[ell[0]]+[add(mul(1-2*kappa,zz),mul(kappa,sub(v,h))) for zz in ell[1:]]
  tau2=[tau[0]]+[add(mul(1-2*kappa,zz),mul(kappa,sub(g,h))) for zz in tau[1:]]
  for l,t in product(ell2,tau2):
   out.append((high_cost(l,t,d),))
  # Minimal, exceptional top monomial, scan a4 (or b4 in swapped orientation).
  for lscan,rscan,rightheld,guard in [(X[1],X[4],X[2],plus),(X[4],X[1],X[5],minus)]:
   Ebase=common
   excess=sub(rscan,add(mul(4,lscan),mul(5,rightheld)))
   for extra in (ZERO,excess):
    for l,t in product(ell,tau):
     out.append((*guard,ge(add(Ebase,extra),R),high_cost(l,t,d)))
   for l,t in product(ell,tau): out.append((*guard,ge(lscan,R),high_cost(l,t,d)))
 else:
  for l,t in product(ell,tau):
   out.append((high_cost(l,t,d),))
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
  if (p,q)==(3,4):
   total_hi=ranges[P][1]+ranges[Q][1]
   for extra,H in [(F(33273,100000)-F(1,3),F(123,4000)),(F(16649,50000)-F(1,3),F(77,2500)),(F(16673,50000)-F(1,3),F(309,10000)),(F(1,4000),F(619,20000)),(F(1,2500),F(31,1000)),(F(1,1250),F(311,10000)),(F(1,1000),F(623,20000))]:
    if total_hi<=F(1,3)+extra:
     bound=C(H)
     break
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
 if len(argv)>2:
  with gzip.GzipFile(argv[2],'wb',mtime=0) as out:out.write(json.dumps({'threshold':str(R),'tape':tape},separators=(',',':')).encode())

