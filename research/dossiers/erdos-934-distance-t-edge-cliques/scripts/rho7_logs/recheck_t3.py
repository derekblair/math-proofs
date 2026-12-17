# Round-7 recheck of the t=3 constants with the corrected Err_G (7 rho-bar; 124.2 -> 124.2*7/6).
# Run from scripts/ (uses the already-corrected tstab_budget.py, weighted/, l2/).
import sys, os
from mpmath import mpf
here=os.path.dirname(os.path.abspath(__file__)); base=os.path.dirname(here)
sys.path.insert(0,os.path.join(base,'weighted')); sys.path.insert(0,os.path.join(base,'l2'))
src0=open(os.path.join(base,'tstab_budget.py')).read().split('print("Formal check')[0]
def tstab(eps,alpha=mpf(2)/3,K=44):
    src=src0.replace("def budget(eps, verbose=False):","def budget(eps, verbose=False, alpha=mpf(2)/3):").replace("zeta=eps**(mpf(2)/3)","zeta=eps**alpha").replace("beta0=44*eps/zeta","beta0=%s*eps/zeta"%K)
    ns={}; exec(src,ns)
    try: return ns['budget'](eps,alpha=alpha)[0]
    except AssertionError: return mpf(1)
def bis(f,lo,hi,n=40):
    lo,hi=mpf(lo),mpf(hi)
    for _ in range(n):
        m=(lo+hi)/2
        if f(m): lo=m
        else: hi=m
    return lo
a=mpf('0.832')
print("T_STAB zeta=eps^(2/3): eps0=10^%.3f, total at 1e-44 = %.4f"%(bis(lambda l: tstab(mpf(10)**l)<0,-60,-30),tstab(mpf('1e-44'))))
print("T_STAB zeta=eps^0.832: eps0=10^%.3f, total at 1e-36 = %.4f"%(bis(lambda l: tstab(mpf(10)**l,a)<0,-60,-30),tstab(mpf('1e-36'),a)))
print("T_STAB 1e-36 DS-3 break-even: %.2f"%bis(lambda K: tstab(mpf('1e-36'),a,K)<0,44,400))
import weighted_budget as W
W.K_C0=mpf(44); b=W.best_zstar(mpf('1e-17'),theta=mpf('0.2')); print("WEIGHTED theta=1/5 at 1e-17: %.4f; eps0=10^%.3f"%(b[0],W.threshold(theta=mpf('0.2'))))
W.K_C0=mpf(132); b=W.best_zstar(mpf('1e-17'),theta=mpf('0.2')); print("WEIGHTED K3=132 at 1e-17: %.4f"%b[0])
import l2_budget as L
e1=mpf('0.05')
for K in ['44','20.01','60.03','132']:
    L.K_C0=mpf(K); b=L.best(mpf('1e-11'),eta1=e1); print("L2 eta1=1/20 K3=%s at 1e-11: %.4f"%(K,b[0]))
L.K_C0=mpf(44); print("L2 eps0=10^%.3f"%L.threshold(eta1=e1))
def ok(K):
    L.K_C0=K; b=L.best(mpf('1e-11'),eta1=e1); return b is not None and b[0]<0
print("L2 K3 break-even at 1e-11: %.2f"%bis(ok,44,300,30))
