# Round 47, Lemma 47.2: P0-projected eps^(3,base) norm.  The per-root Minkowski step is
#   ||P0 sym M(v)|| >= ||P0 sym(a_v - 50)|| - ||P0 sym eps(v)||,  P0 sym eps = sum_k P0 sym eps^(k) (linear),
# and ||P0 sym X|| <= ||X||_F, so N_eps may use ||P0 sym eps^(3,base)|| in place of ||eps^(3,base)||_F.
# ||P0 D||^2 = 2 sum d^2 - 1/2 sum R^2 + S^2/5 for symmetric zero-diagonal D (pair values d, row sums R, total S): p0norm2.
# Exact eps^(3,base) (all cp2=2 profiles have lam2 = 0, so lat = 0 at both anchors; entries are exactly 2 per anchor pair):
#   h=0: d=2 on two disjoint pairs     -> 16 - 8 + 16/5  = 56/5
#   h=1: d=2 on two pairs sharing i    -> 16 - 12 + 16/5 = 36/5
#   h=2: d=4 on one pair               -> 32 - 16 + 16/5 = 96/5
# cp2=1: d = 2 - lam2 on one pair      -> (6/5)(2-lam2)^2.   (cp3=1 left unchanged.)
# Output /var/tmp/e934/r47_m1hp0.pkl {(P index, h or -1): Fraction}.
import sys,pickle
sys.path.insert(0,'../r21'); sys.path.insert(0,'../r22')
from fractions import Fraction as F
import g6_stage1 as S1
from g6_stage1 import evalp, K6of, sqlo, sqhi, Xov, X3min, p0norm2
from stage1_beta import Nge4
import itertools
def p0(dd):   # dd: {pair (i,j) i<j: value}
    PAIRS=list(itertools.combinations(range(6),2)); d=[F(dd.get(q,0)) for q in PAIRS]
    R=[sum(d[t] for t,(i,j) in enumerate(PAIRS) if a in (i,j)) for a in range(6)]
    return 2*sum(x*x for x in d)-F(1,2)*sum(r*r for r in R)+sum(d)**2/5
assert p0({(0,1):2,(2,3):2})==F(56,5) and p0({(0,1):2,(0,2):2})==F(36,5) and p0({(0,1):4})==F(96,5) and p0({(0,1):1})==F(6,5)
N3P0={0:sqhi(F(56,5)),1:sqhi(F(36,5)),2:sqhi(F(96,5))}
def Neps_p0(p,Cmax,h):
    v=S1.Neps(p,Cmax)
    if p['cp3']==0 and p['cp2']==2: assert p['lam2']==0; v=v-sqhi(32)+N3P0[h]
    elif p['cp3']==0 and p['cp2']==1: v=v-sqhi(2*(2-p['lam2'])**2)+abs(2-p['lam2'])*sqhi(F(6,5))
    return v
if __name__=="__main__":
    P=pickle.load(open('/var/tmp/e934/r21_prof4.pkl','rb')); M1=pickle.load(open('/var/tmp/e934/r27_M1.pkl','rb'))
    kp,a2,a3,beta=4,40,240,15; fmax=3; Cmax=2
    ev=[evalp(p,fmax) for p in P]; K6,_=K6of(P,ev,kp,Cmax); N=Nge4(P)
    out={}; worse=0
    for i,(p,x) in enumerate(zip(P,ev)):
        if p['cp3'] or p['cp2']==0: continue
        lhs=x['U']+4*K6*x['c6']+4*a2*p['cp2']+3*a3*p['cp3']-a2*Xov(p)-(a3-2*a2)*X3min(p)+F(2*N,6)*beta*x['c6']
        for h in ((0,1,2) if p['cp2']==2 else (-1,)):
            lo=sqlo(x['LB0'])-x['Ebad']-Neps_p0(p,Cmax,h); rhs=lo*lo if lo>0 else F(0); out[(i,h)]=lhs-rhs
            worse+=out[(i,h)]>M1[i]
    pickle.dump(out,open('/var/tmp/e934/r47_m1hp0.pkl','wb'))
    print("K6",K6,"N",N,"columns",len(out),"entries above M1 (must be 0)",worse)
    print(275989,[float(out[(275989,h)]) for h in (0,1,2)],"M1",float(M1[275989]))
    for i in (220384,):
        print(i,float(out[(i,-1)]),"M1",float(M1[i]))
