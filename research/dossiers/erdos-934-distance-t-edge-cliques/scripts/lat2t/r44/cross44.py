# Round 44 (exploratory): is the "cross" pattern of 44.4 feasible in the per-root model for a cp2=2 profile at h=1?
# Cross: the doubling at the private branch of each anchor comes from a class anchored at the OTHER anchor
# (anchor a's private branch is doubled by a class anchored at a' != a, which has that branch as its fresh branch).
# Variants: CROSS (both), SAME (both doubled by own-anchor class: l=2 at u_1 and u_2), MIX.
import os, sys
os.environ.setdefault('R43','2')
H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,os.path.join(H,'..','r37')); sys.path.insert(0,os.path.join(H,'..','r43'))
import numpy as np, scipy.sparse as sp
from scipy.optimize import milp, LinearConstraint, Bounds
from vmodel37 import model
import t43
def test(i,mode):
    p=t43.prof(i); rep=((0,1),(0,2)); keys,rows,ub,cls=model(p,rep); nv=len(keys)
    R=[];lo=[];hi=[]
    for nm,co,l,hh in rows:
        R.append(co); lo.append(-np.inf if l is None else l); hi.append(np.inf if hh is None else hh)
    priv={0:1,1:2}   # anchor 0 = (0,1) private branch 1; anchor 1 = (0,2) private branch 2
    def dbl(b,anc_ok):
        return {ci:1 for ci,cl in enumerate(cls) if b in cl[2] and cl[3][cl[2].index(b)]>=2 and any(a in cl[4] for a in anc_ok)}
    for a,b in priv.items():
        other=1-a
        want={'CROSS':[other],'SAME':[a],'MIX':[other] if a==0 else [a]}[mode]
        co=dbl(b,want)
        if not co: return 'no such class'
        R.append(co); lo.append(1); hi.append(np.inf)
    A=sp.lil_matrix((len(R),nv))
    for r,co in enumerate(R):
        for j,v in co.items(): A[r,j]=v
    res=milp(np.zeros(nv),constraints=LinearConstraint(A.tocsr(),lo,hi),integrality=np.ones(nv),bounds=Bounds(0,ub),options=dict(time_limit=120))
    return {0:'FEASIBLE',2:'INFEASIBLE',1:'timeout'}.get(res.status,res.status)
if __name__=="__main__":
    for i in [int(a) for a in sys.argv[1].split(',')]:
        for mode in ('CROSS','SAME','MIX'): print(i,mode,test(i,mode),flush=True)
