# formal array: absolute bound / effective-rank numbers for E_psi (Δ large)
import sys
from mpmath import mpf, mp
mp.dps=60
sys.argv=[sys.argv[0],'3']; 
exec(open('formal_krein.py').read().split('t=int(sys.argv[1])')[0])
for t in range(3,9):
    D=mpf(10)**8
    ths,U,m,k,n=data(t,D); ip=len(ths)-1   # psi = last (θ=-Δ/2)
    mpsi=m[ip]
    supp=sum(m[kk] for kk in range(len(ths)) if abs(sum(k[l]*U[ip][l]**2*U[kk][l] for l in range(t+1)))>mpf(10)**-40*n)
    eff=n/sum(k[l]*U[ip][l]**4 for l in range(t+1))   # tr(E∘E)^2/||E∘E||_F^2 = n / Σ_l k_l u^4   (E∝Ψ)
    print(f"t={t}: m_psi={float(mpsi):.1f} (2*4^(t-1)={2*4**(t-1)}), m(m+1)/2={float(mpsi*(mpsi+1)/2):.3e}, eff-rank(E∘E)={float(eff):.3e}, ratio={float(eff/(mpsi*(mpsi+1)/2)):.4f}, Σ m_k over supp(q_psipsi)={float(supp):.3e}")
