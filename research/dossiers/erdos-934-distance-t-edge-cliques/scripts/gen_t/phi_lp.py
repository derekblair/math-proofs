# Limit Krein functional Phi_t on polynomials (exact pattern from krein_t.py, re-checked numerically below):
#   Phi_t(u^p) = 4^(2t-1-p) for p<=t ; = 2^(2t-1) + (-1)^(t+1) 2^(3t-2) (-1/2)^p for p>t.
# LP: min Phi_t(h) over deg-d h >= 0 on [-1,1] (grid + exact check), normalised by mean of h on grid = 1.
import numpy as np, mpmath as mp
from scipy.optimize import linprog
from fractions import Fraction as Fr
from krein_t import data
def phi_mom(t,p):
    if p<=t: return Fr(4)**(2*t-1-p)
    return Fr(2)**(2*t-1)+(-1)**(t+1)*Fr(2)**(3*t-2)*Fr(-1,2)**p
def check_pattern(t,D=2**40):
    ev,m,mu,U,k,n=data(t,D)
    return max(abs(float(sum(mu[i]*(ev[i]/D)**p for i in range(t+1)))-float(phi_mom(t,p)))/max(1,float(phi_mom(t,p))) for p in range(12))
def lp(t,d,N=4001):
    x=np.cos(np.linspace(0,np.pi,N))
    V=np.vander(x,d+1,increasing=True)
    cvec=np.array([float(phi_mom(t,p)) for p in range(d+1)])
    res=linprog(cvec,A_ub=-V,b_ub=np.zeros(N),A_eq=V.mean(0)[None,:],b_eq=[1],bounds=[(None,None)]*(d+1),method='highs')
    return res.fun,res.x
if __name__=="__main__":
    for t in range(3,6):  # monomial-basis LP is ill-conditioned beyond t=5; exact Thm 4 covers all t
        print(f"t={t}: pattern max rel err at D=2^40: {check_pattern(t):.2e};  mu(1)=2^{2*t-1}, mu(-1/2)={(-1)**(t+1)}*2^{3*t-2}")
        for d in range(1,t+3):
            f,c=lp(t,d)
            mn=min(np.polynomial.polynomial.polyval(np.linspace(-1,1,200001),c))
            print(f"   deg {d}: min Phi = {f: .6g}  (min h on [-1,1] = {mn:.2e})" + ("  <-- KREIN FAILS" if f< -1e-7 else ""))
