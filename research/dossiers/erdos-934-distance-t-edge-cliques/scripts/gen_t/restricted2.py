import numpy as np
from scipy.optimize import linprog
from restricted_lp import S
def best(t,allowed,N=8001):
    x=np.cos(np.linspace(0,np.pi,N)); d=t+1
    V=np.vander(x,d+1,increasing=True); s=S(t)
    cost=np.r_[s,np.zeros(d+1)]; I=np.eye(d+1)
    Aub=np.vstack([np.c_[-V,np.zeros((N,d+1))],np.c_[I,-I],np.c_[-I,-I]]); bub=np.zeros(N+2*(d+1))
    bounds=[(None,None) if j in allowed else (0,0) for j in range(d+1)]+[(0,None)]*(d+1)
    r=linprog(cost,A_ub=Aub,b_ub=bub,A_eq=np.r_[np.zeros(d+1),s][None,:],b_eq=[1],bounds=bounds,method='highs')
    c=r.x[:d+1]; return -r.fun, c/np.abs(c).max()
for t in range(3,12):
    al={0,1,t-1,t,t+1}
    tol,c=best(t,al)
    nz={j:round(c[j],5) for j in range(t+2) if abs(c[j])>1e-9}
    xs=np.linspace(-1,1,400001); hmin=np.polynomial.polynomial.polyval(xs,c).min()
    print(f"t={t} allowed j in {sorted(al)}: tol={tol:.5f} coeffs={nz} min h={hmin:.1e}")
