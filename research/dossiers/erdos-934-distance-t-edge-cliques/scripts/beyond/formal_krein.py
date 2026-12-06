# Round 8 (B) probe: spectral data of the formal extremal array {Δ,Δ-1,...,Δ-1; 1,...,1,Δ/2} as a hypothetical DRG.
# Krein parameters (normalised) K_ijk = sum_l (k_l/n) u_i(l) u_j(l) u_k(l) for all eigenvalue triples; most negative relative to L1 scale.
import sys
from mpmath import mp, mpf, matrix, eig, fabs
mp.dps=60
def data(t,D):
    D=mpf(D); b=[D]+[D-1]*(t-1); c=[mpf(1)]*(t-1)+[D/2]
    a=[mpf(0)]*t+[D-c[-1]]
    k=[mpf(1)]
    for i in range(t): k.append(k[-1]*b[i]/c[i])
    n=sum(k)
    T=matrix(t+1,t+1)
    for i in range(t+1):
        T[i,i]=a[i]
        if i<t: T[i+1,i]=b[i]   # column form: A*A_i = b_{i-1}A_{i-1}+a_iA_i+c_{i+1}A_{i+1}
        if i<t: T[i,i+1]=c[i]
    # spherical functions: u_0=1,u_1=θ/Δ, θ u_i = c_i u_{i-1}+a_i u_i + b_i u_{i+1}
    ev=eig(T)[0]
    ths=sorted([e.real for e in ev],reverse=True)
    U=[]
    for th in ths:
        u=[mpf(1),th/D]
        for i in range(1,t):
            u.append((th*u[i]-c[i-1]*u[i-1]-a[i]*u[i])/b[i])
        U.append(u)
    m=[n/sum(k[l]*u[l]**2 for l in range(t+1)) for u in U]
    return ths,U,m,k,n
t=int(sys.argv[1]); D=float(sys.argv[2]) if len(sys.argv)>2 else 1e8
ths,U,m,k,n=data(t,D)
print(f"t={t} Δ={D:g} n/Δ^(t-1)={float(n/mpf(D)**(t-1)):.4f}")
for th,mm in zip(ths,m): print(f"  θ/Δ={float(th/D): .6f}  mult/n={float(mm/n):.3e}  mult/Δ^(t-1)={float(mm/mpf(D)**(t-1)):.4e}")
worst=[]
r=len(ths)
for i in range(r):
  for j in range(i,r):
    for kk in range(r):
      s=sum(k[l]/n*U[i][l]*U[j][l]*U[kk][l] for l in range(t+1))
      L1=sum(k[l]/n*fabs(U[i][l]*U[j][l]*U[kk][l]) for l in range(t+1))
      if s<0: worst.append((float(s/L1),float(s),i,j,kk))
worst.sort()
print("negative Krein (normalised by L1 scale), worst 6: (ratio, value, i,j,k) indices into θ list")
for w in worst[:6]: print("  ",w)
