# Round 47: h-aware stage-1 margin for cp2 = 2 roots.  The only h-dependent piece of N_eps is the eps^(3,base) term
# (R10.3 item 3): eps3_ij = sum_{z: p3(z)>=2, i,j in br(z)} r_j(z)(4 - p3(z) - lat(z)), |4-2-lat| <= 2 at a p3=2 anchor.
# Anchor z_t (t=1,2) puts entries of size <= 2 at (a_t,b_t),(b_t,a_t), A_t={a_t,b_t}.  h=|A1 cap A2|:
#   h=2: the two anchors hit the same two entries -> ||eps3base||_F <= sqrt(2*4^2) = 4 sqrt2  (= old bound, tight)
#   h<=1: four distinct entries                  -> ||eps3base||_F <= sqrt(4*2^2) = 4.
# So N_eps^h = N_eps - (4 sqrt2 - 4)[h<=1]; rhs^h = (sqrt LB0 - Ebad - N_eps^h)_+^2 >= rhs, M1^h = lhs - rhs^h <= M1.
# Output /var/tmp/e934/r47_m1h.pkl {(P index, h): Fraction}.  Validation: M1^2 == M1 exactly (merged h reproduces r27).
import sys,pickle
sys.path.insert(0,'../r21'); sys.path.insert(0,'../r22')
from fractions import Fraction as F
import g6_stage1 as S1
from g6_stage1 import evalp, K6of, sqlo, sqhi, Xov, X3min
from stage1_beta import Nge4
def Neps_h(p,Cmax,h):
    v=S1.Neps(p,Cmax)
    if p['cp2']==2 and p['cp3']==0 and h<=1: v=v-sqhi(32)+4
    return v
if __name__=="__main__":
    P=pickle.load(open('/var/tmp/e934/r21_prof4.pkl','rb')); M1=pickle.load(open('/var/tmp/e934/r27_M1.pkl','rb'))
    kp,a2,a3,beta=4,40,240,15; fmax=3; Cmax=2
    ev=[evalp(p,fmax) for p in P]; K6,_=K6of(P,ev,kp,Cmax); N=Nge4(P)
    out={}; bad=0
    for i,(p,x) in enumerate(zip(P,ev)):
        if p['cp2']!=2: continue
        lhs=x['U']+4*K6*x['c6']+4*a2*p['cp2']+3*a3*p['cp3']-a2*Xov(p)-(a3-2*a2)*X3min(p)+F(2*N,6)*beta*x['c6']
        for h in (0,1,2):
            lo=sqlo(x['LB0'])-x['Ebad']-Neps_h(p,Cmax,h); rhs=lo*lo if lo>0 else F(0); out[(i,h)]=lhs-rhs
        bad+=(out[(i,2)]!=M1[i]) or (max(out[(i,h)] for h in (0,1,2))!=M1[i])
    pickle.dump(out,open('/var/tmp/e934/r47_m1h.pkl','wb'))
    print("K6",K6,"N",N,"cp2=2 profiles",len(out)//3,"merge mismatches",bad)
    for i in (275989,):
        print(i,[float(out[(i,h)]) for h in (0,1,2)],"M1",float(M1[i]))
