# Exact-ish (mp, 120 digits) checks on the formal array for t=3..8:
# (1) Phi_t(h_even)= -6*4^(t-2) for h=u^t(1-u) (even t), Phi_t(h_fam) = -9*4^(t-2) for h=(1-u)(1+u)^(t-2)(u-1/4)^2;
# (2) a_h := p^h_{t-1,t-1}/D^(t-1) -> 1/3+(2/3)(-1/2)^h for h in {t-1,t}, and -> 0 for 1<=h<=t-2 ... (printed);
# (3) G_psi(h)/G_psi(0) -> (-1/2)^h.
import mpmath as mp
from krein_t import data
mp.mp.dps=120
def phi(t,D,h):
    ev,m,mu,U,k,n=data(t,D); return sum(mu[i]*h(ev[i]/D) for i in range(t+1))
for t in range(3,9):
    D=mp.mpf(2)**40
    he=lambda u,t=t:u**t*(1-u); hf=lambda u,t=t:(1-u)*(1+u)**(t-2)*(u-mp.mpf(1)/4)**2
    s=f"t={t}: Phi(fam)={mp.nstr(phi(t,D,hf),10)} (pred {-9*4**(t-2)})"
    if t%2==0: s+=f"  Phi(u^t(1-u))={mp.nstr(phi(t,D,he),10)} (pred {-6*4**(t-2)})"
    print(s)
    ev,m,mu,U,k,n=data(t,D)
    P=[[U[l][i]*k[i] for i in range(t+1)] for l in range(t+1)]  # P_i(theta_l)=k_i u_i(theta_l)
    def p(h,i,j): return sum(m[l]*P[l][i]*P[l][j]*P[l][h] for l in range(t+1))/(n*k[h])
    print("   a_h:",[mp.nstr(p(h,t-1,t-1)/D**(t-1),6) for h in range(t+1)]," pred",[round(1/3+(2/3)*(-0.5)**h,6) for h in range(t+1)])
    psi=[mp.mpf(-0.5)**d for d in range(t+1)]
    G=[sum(p(h,i,j)*psi[i]*psi[j] for i in range(t+1) for j in range(t+1)) for h in range(t+1)]
    print("   G(h)/G(0):",[mp.nstr(G[h]/G[0],6) for h in range(t+1)])
