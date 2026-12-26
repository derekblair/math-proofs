
import sys
sys.path.insert(0,'../r21')
from fractions import Fraction as F
from g6_stage1 import evalp, K6of, sqlo, Neps, Xov, X3min
def Nge4(P):
    return max(sum(n for t,n in p['types'] if t[2]>=4) for p in P if p['cp2']+p['cp3']>=1)
def run_beta(kp,a2,a3,beta,P):
    """My Stage 1 with the corrected Moon-Moser supply beta*(2*N/6)*c6 (CHARGES_22.md). The -beta*tau cost is in Stage 2."""
    fmax=2 if 3*kp<=9 else 3; Cmax=1 if 3*kp<=6 else 2
    ev=[evalp(p,fmax) for p in P]; K6,_=K6of(P,ev,kp,Cmax); N=Nge4(P)
    surv=[]
    for p,x in zip(P,ev):
        lo=sqlo(x['LB0'])-x['Ebad']-Neps(p,Cmax); rhs=lo*lo if lo>0 else F(0)
        lhs=x['U']+4*K6*x['c6']+4*a2*p['cp2']+3*a3*p['cp3']-a2*Xov(p)-(a3-2*a2)*X3min(p)+F(2*N,6)*beta*x['c6']
        if lhs>=rhs: surv.append((p,x,lhs))
    return K6,N,surv
