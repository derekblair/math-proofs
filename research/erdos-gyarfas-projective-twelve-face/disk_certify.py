from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
from disk_model import cases,N
import json
for tag,U,B,R,T in cases():
 A=np.array(U+R,dtype=float).T
 b=np.array(B+T,dtype=float)
 s=len(U)+len(R)
 opt=linprog(np.zeros(s),A_ub=np.vstack((-A,b)),b_ub=np.array([0]*N+[-1.0]),bounds=[(0,None)]*len(U)+[(None,None)]*len(R),method='highs')
 if not opt.success: raise RuntimeError(('missing',tag))
 c=[F(float(t)).limit_denominator(1000000) if abs(t)>1.e-9 else F(0) for t in opt.x]
 assert all(y>=0 for y in c[:len(U)])
 assert sum(x*y for x,y in zip(B+T,c))<=-1
 assert all(sum(r[j]*x for r,x in zip(U+R,c))>=0 for j in range(N))
 print(json.dumps([tag,[[i,str(x)] for i,x in enumerate(c) if x]],separators=(',',':')))
