from fractions import Fraction as F
from math import isqrt
from bisect import bisect_right
import json
from functools import lru_cache
from itertools import product
from collections import Counter
from sys import argv
mode=argv[1] if len(argv)>1 else '--read'
path=argv[2] if len(argv)>2 else 'certificate247.json'
if mode=='--write':
 import numpy as np
 from scipy.optimize import linprog
 transcript=[]
 R=F(argv[3]) if len(argv)>3 else F(247,1000)
elif mode=='--read':
 doc=json.load(open(path))
 transcript=doc['transcript']
 R=F(doc['threshold'])
else: raise ValueError(mode)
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
 if mode=='--read':
  sparse=transcript[i]
  if sparse is None:return False
  total=add(*(mul(F(v),rows[j]) for j,v in sparse))
  assert all(F(v)>=0 for _,v in sparse)
  strict=sum(min(0,x) for x in total[:6])+total[6]
  assert strict>0,(i,strict)
  stats['exact infeasible']+=1
  return True
 Flt=np.asarray([arr(r) for r in rows])
 A=np.concatenate((Flt[:,:6],-np.ones((len(rows),1))),axis=1)
 out=linprog([0]*6+[1],A_ub=A,b_ub=-Flt[:,6],bounds=[(0,1)]*6+[(None,None)],method='highs')
 assert out.success,out.message
 if out.fun<1e-8:
  transcript.append(None)
  return False
 y=[max(F(0),F(float(-v)).limit_denominator(10**8)) for v in out.ineqlin.marginals]
 total=add(*(mul(v,r) for v,r in zip(y,rows) if v))
 strict=sum(min(0,x) for x in total[:6])+total[6]
 if strict<=0:
  transcript.append(None)
  return False
 transcript.append([(j,str(v)) for j,v in enumerate(y) if v])
 stats['exact infeasible']+=1
 return True
ABCS=(a,b,c)
def h_upper(v,g,A,G):
 # Either McCormick upper plane is valid on this closed rectangle.
 u0,v0=A;w0,x0=G
 U=add(mul(u0,g),mul(x0,v),C(-u0*x0))
 V=add(mul(v0,g),mul(w0,v),C(-v0*w0))
 return mul(F(9,8),U if v0-u0>=x0-w0 else V)
@lru_cache(maxsize=8)
def rank_table(p,q):
 # Square bidegree invariant. Each rational pair is (strict sum cap, h).
 best=F(0); tables=[]
 for i in range(1000,10000,2):
  h=F(i,200000); gap=1-2*h*p*q
  if gap<=0:break
  w=F(isqrt(2*h.numerator*10**18//h.denominator),10**9)
  s=p+q
  if w<=h*s:continue
  c=(w-h*s)/gap
  if c>min(w,F(1,max(p,q))):continue
  B=F(2,3)*w+(w-h*s)**3/(6*h*gap)
  if 2*B>best:
   best=2*B; tables.append((best,h))
 return [b for b,h in tables],[h for b,h in tables]
def opts(p,q,h):
 P,Q=p-3,q-3
 v,g=ABCS[P],ABCS[Q];f=ABCS[3-P-Q]
 ell=[mul(F(1,2),sub(v,h)),sub(X[P],h),sub(X[P+3],h)]
 tau=[mul(F(1,2),sub(g,h)),sub(X[Q],h),sub(X[Q+3],h)]
 common=add(f,h)
 exps=[add(common,mul(F(1,p+q),w)) for w in ell+tau]
 exps += [add(common,mul(F(1,2*(p+q)),add(mul(p,l),mul(q,t)))) for l,t in product(ell,tau)]
 return [ge(e,R) for e in exps]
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
  enlarged=rows+(candidate,)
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
  caps,heights=rank_table(p,q)
  i=bisect_right(caps,ranges[P][1]+ranges[Q][1])
  if i<len(caps):
   oldmid=F(9,8)*sum(ranges[P])*sum(ranges[Q])/4
   if heights[i]<oldmid:bound=C(heights[i])
  listpq=opts(p,q,bound)
  active=[row for row in listpq if not inf(bounded+(row,))]
  if not active:return True
  options.append(active)
 options.sort(key=len)
 if cover_orientations(bounded,options,pairs):return True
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

 assert stats['lp']==len(transcript)
 if mode=='--write':json.dump({'threshold':str(R),'transcript':transcript},open(path,'w'),separators=(',',':'))
