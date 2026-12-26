# Round 49, Lemma 48.2 (Peter _96, premise Cleveland _98): anchor-lateral edge charge 6/sqrt5 (p0norm2 <= 36/5) instead of sqrt12.
# Witness order: fix the witness t per (z,c) BEFORE expanding j. For the {a,b} anchor z and ordinary branch c the R10.3 bracket
# count{x in N(z) cap N4(v): f_x(c) >= 1} - 2 has no j, and r_a(z) = r_b(z) = 1, so (c,a),(c,b) carry one shared u (or none).
# Reverse coefficients v (at (a,c)), w (at (b,c)) free in [-2,2].  x=(u+v)/2, y=(u+w)/2, f=(6/5)(x^2+y^2)-(3/5)xy convex ->
# max over the cube corners (and u absent) = 36/5.
import sys,pickle,itertools
sys.path.insert(0,'../r21'); sys.path.insert(0,'../r22'); sys.path.insert(0,'../r47')
from fractions import Fraction as F
import g6_stage1 as S1, hmub48 as H48
from g6_stage1 import evalp, K6of, sqlo, sqhi, Xov, X3min, Pi1
from stage1_beta import Nge4
from hmub47p0 import p0
def mx():
    best=F(0)
    for u in (None,-2,2):
        for v in (-2,2,0):
            for w in (-2,2,0):
                uu=0 if u is None else u
                best=max(best,p0({(0,2):F(uu+v,2),(1,2):F(uu+w,2)}))
    return best
assert mx()==F(36,5)
def Neps482(p,Cmax,h):
    v=H48.Neps48(p,Cmax,h)
    if p['cp2']==1 and p['cp3']==0: v=v-p['lam2']*sqhi(12)+p['lam2']*sqhi(F(36,5))
    return v
if __name__=="__main__":
    P=pickle.load(open('/var/tmp/e934/r21_prof4.pkl','rb')); M1=pickle.load(open('/var/tmp/e934/r27_M1.pkl','rb'))
    old=pickle.load(open('/var/tmp/e934/r48_m1p0all.pkl','rb'))
    kp,a2,a3,beta=4,40,240,15; fmax=3; Cmax=2
    ev=[evalp(p,fmax) for p in P]; K6,_=K6of(P,ev,kp,Cmax); N=Nge4(P)
    out=dict(old); ch=0
    for i,(p,x) in enumerate(zip(P,ev)):
        if not (p['cp2']==1 and p['cp3']==0 and p['lam2']>0): continue
        lhs=x['U']+4*K6*x['c6']+4*a2*p['cp2']+3*a3*p['cp3']-a2*Xov(p)-(a3-2*a2)*X3min(p)+F(2*N,6)*beta*x['c6']
        lo=sqlo(x['LB0'])-x['Ebad']-Neps482(p,Cmax,-1); rhs=lo*lo if lo>0 else F(0); m=lhs-rhs
        assert m<=old[(i,-1)]; out[(i,-1)]=m; ch+=1
    pickle.dump(out,open('/var/tmp/e934/r49_m1p0_482.pkl','wb'))
    print("lam2>0 cp2=1 columns changed",ch,"(others identical to r48)")
