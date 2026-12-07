from fractions import Fraction as F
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
def h_upper(g,A,G):
 # Product upper planes; take the tighter one at an off-center interior point, either valid.
 u,v=A;w,x=G
 U=add(mul(u,g),mul(x,a),C(-u*x))
 V=add(mul(v,g),mul(w,a),C(-v*w))
 return mul(F(9,8),U if v-u>=x-w else V)
def opts(q,h):
 g=b if q==4 else c;f=c if q==4 else b
 Q=q-3
 ell=[mul(F(1,2),sub(a,h)),sub(X[0],h),sub(X[3],h)]
 tau=[mul(F(1,2),sub(g,h)),sub(X[Q],h),sub(X[Q+3],h)]
 common=add(f,h)
 exps=[add(common,mul(F(1,3),w)) for w in ell+tau]
 exps += [add(common,mul(F(1,2*(3+q)),add(mul(3,l),mul(q,t)))) for l,t in product(ell,tau)]
 return [ge(e,R) for e in exps]
def recurse(base,ranges,depth=0):
 global mx
 mx=max(mx,depth);stats['nodes']+=1
 if stats['nodes']%100==0:print('progress',R,stats,'depth',mx,flush=True)
 bounded=base+tuple(v for t,(L,H) in zip((a,b,c),ranges) for v in (ge(t,L),sub(t,C(H))))
 if inf(bounded):return True
 rows4=opts(4,h_upper(b,ranges[0],ranges[1]));rows5=opts(5,h_upper(c,ranges[0],ranges[2]))
 R4=[i for i in rows4 if not inf(bounded+(i,))]
 if not R4:return True
 R5=[i for i in rows5 if not inf(bounded+(i,))]
 if not R5:return True
 if all(inf(bounded+(i,j)) for i in R4 for j in R5):return True
 if depth>=27:
  print('UNRESOLVED',ranges,base,flush=True);return False
 idx=max(range(3),key=lambda i:ranges[i][1]-ranges[i][0])
 L,H=ranges[idx];B=(L+H)/2
 return all(recurse(base,ranges[:idx]+(cell,)+ranges[idx+1:],depth+1) for cell in ((L,B),(B,H)))
if __name__=='__main__':
 for i,j in product(range(3),repeat=2):
  if i>j:continue # symmetric endpoints
  u,v=X[i],X[3+j]
  largest=tuple(sub(w,u) for w in X[:3] if w!=u)+tuple(sub(w,v) for w in X[3:] if w!=v)
  modfail=[(ge(sub(sub(m,u),v),R),),(ge(add(m,mul(-1,W[0]),mul(i+2,u)),R),ge(add(m,mul(-1,W[1]),mul(j+2,v)),R))]
  for branch in modfail:
   ok=recurse(BASE+largest+branch,((F(0),F(2,3)),(F(0),F(1,2)),(F(0),F(2,5))))
   print('case',i,j,len(branch),ok,stats,'depth',mx,flush=True)
   assert ok
 print('EXACT CERTIFIED',R,stats,'max depth',mx,flush=True)

 assert stats['lp']==len(transcript)
 if mode=='--write':json.dump({'threshold':str(R),'transcript':transcript},open(path,'w'),separators=(',',':'))
