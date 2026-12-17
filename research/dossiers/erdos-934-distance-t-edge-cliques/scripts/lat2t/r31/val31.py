# Validation: full-pattern gen30 LP (no column generation) on the same placement(s), compared with cg31.
import sys,pickle,time,numpy as np
sys.path.insert(0,'../r21'); sys.path.insert(0,'../r27'); sys.path.insert(0,'../r30')
from g6_enum import key
from scipy.optimize import linprog
import cg31, gen30
P=pickle.load(open('/var/tmp/e934/r21_prof4.pkl','rb'))
V=pickle.load(open('/var/tmp/e934/r28_verdicts.pkl','rb'))
KP={key(p):p for p in P}
sel=[KP[k] for k,v in V.items() if not v and KP[k]['cp2']==KP[k]['cp3']==KP[k]['e']==0]
for pi,ci in [(0,0),(0,1),(1,0)]:
    p=sel[pi]; a=cg31.gen31.configs(p)[ci][0]
    t=time.time(); st=cg31.lp_case(p,a)[0]; t1=time.time()-t
    var,A,lo,hi,ub=gen30.build(p,{q:a.get(q,0) for q in gen30.Q},())
    lo=np.array(lo,float); hi=np.array(hi,float)
    eq=np.isfinite(lo)&(lo==hi); u=np.isfinite(hi)&~eq; l=np.isfinite(lo)&~eq
    from scipy.sparse import vstack
    res=linprog(np.zeros(A.shape[1]),A_eq=A[eq],b_eq=hi[eq],A_ub=vstack([A[u],-A[l]]),b_ub=np.concatenate([hi[u],-lo[l]]),bounds=[(0,None if not np.isfinite(x) else x) for x in ub],method='highs')
    full={0:'feasible',2:'infeasible'}.get(res.status,'status%d'%res.status)
    print("profile",pi,"placement",ci,"cg31:",st,"%.0fs"%t1,"full LP:",full,"%.0fs"%(time.time()-t-t1),"AGREE" if st==full else "DISAGREE",flush=True)
