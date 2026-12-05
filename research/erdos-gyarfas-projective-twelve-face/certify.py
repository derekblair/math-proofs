"""Optional floating-point candidate generator; not part of trusted verification."""
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
from model import cases,w,N
import json,sys
out={}
for tag,U,B,E,T in cases():
    A=np.array(U+E,dtype=float).T; rhs=np.array(B+T,dtype=float)
    size=len(U)+len(E)
    bounds=[(0,None)]*len(U)+[(None,None)]*len(E)
    for typ,obj,bound in (('upper',w,F(259,10)),('infeasible',[0]*N,F(-1))):
        sol=linprog(np.zeros(size),A_ub=np.vstack((-A,rhs)),
                    b_ub=np.array([-i for i in obj]+[float(bound)]),bounds=bounds,method='highs')
        if not sol.success: continue
        for den in (1000,100000,1000000):
            v=[F(float(t)).limit_denominator(den) if abs(t)>1.e-9 else F(0) for t in sol.x]
            if min(v[:len(U)])<0: continue
            if sum(x*y for x,y in zip(B+T,v))>bound:continue
            if any(sum(r[j]*x for r,x in zip(U+E,v))<obj[j] for j in range(N)): continue
            key=','.join(map(str,tag)); out[key]=[typ,[[i,str(x)] for i,x in enumerate(v) if x]]
            break
        else:continue
        break
    else: raise RuntimeError(('certificate not exact',tag))
print(json.dumps(out,sort_keys=True,separators=(',',':')))
print('exact certificates',len(out),file=sys.stderr)
