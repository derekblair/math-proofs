# Per-root formal form for general t (derived: x(h)=6(-1/2)^h, j-walks land at distance j for j<=t, (t+1)-walks split 1/2-1/2 between N_t,N_{t-1}):
#   S_j = 36*4^-j (j<=t), S_{t+1} = 90*4^-t ;  value V(h)=sum c_j S_j = 36 h(1/4) + 81*4^-t c_{t+1}.
# (a) general deg t+1 tests; (b) RESTRICTED tests with c_1=...=c_{t-2}=0 (so only distances 0, t-1, t enter).
# Objective: robustness tolerance tol = -V / sum |c_j| S_j  (scale-free; what the stability chain must beat).
import numpy as np
from scipy.optimize import linprog
def S(t): return np.array([36*4.0**-j for j in range(t+1)]+[90*4.0**-t])
def best(t,restricted,N=6001):
    x=np.cos(np.linspace(0,np.pi,N)); d=t+1
    V=np.vander(x,d+1,increasing=True); s=S(t)
    # variables c (d+1) and a=|c| (d+1): min s.c  s.t. sum a_j s_j = 1, -a<=c<=a, V c>=0
    nv=2*(d+1); cost=np.r_[s,np.zeros(d+1)]
    Aub=[np.c_[-V,np.zeros((N,d+1))]]; bub=[np.zeros(N)]
    I=np.eye(d+1); Aub+= [np.c_[I,-I], np.c_[-I,-I]]; bub+=[np.zeros(d+1)]*2
    Aeq=[np.r_[np.zeros(d+1),s]]; beq=[1]
    bounds=[(None,None)]*(d+1)+[(0,None)]*(d+1)
    if restricted:
        for j in range(1,t-1): bounds[j]=(0,0)
    r=linprog(cost,A_ub=np.vstack(Aub),b_ub=np.concatenate(bub),A_eq=np.array(Aeq),b_eq=beq,bounds=bounds,method='highs')
    return -r.fun, r.x[:d+1]
if __name__=="__main__":
    for t in range(3,11):
        tg,cg=best(t,False); tr,cr=best(t,True)
        # explicit family h_t=(1-u)(1+u)^{t-2}(u-1/4)^2
        P=np.polynomial.polynomial
        ce=P.polymul(P.polymul([1,-1],P.polypow([1,1],t-2)),P.polypow([-0.25,1],2)); s=S(t)
        te=-(ce@s)/(np.abs(ce)@s)
        print(f"t={t}: tol general={tg:.5f}  restricted(c1..c_t-2=0)={tr:.5f}  family (1-u)(1+u)^(t-2)(u-1/4)^2: V*4^t={ce@s*4**t:.3f} tol={te:.5f}")
        cr=cr/np.abs(cr).max(); print("     restricted best coeffs:",np.round(cr,5))
