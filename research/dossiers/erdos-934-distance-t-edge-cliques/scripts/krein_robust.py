# Robustness of the Krein obstruction q^2_33<0 for the formal array {D,D-1,D-1;1,1,D/2}.
# Graph-free PSD form: for ANY graph and ANY functions phi, psi on distances,
#   K = Σ_{v,w} G_phi(v,w) G_psi(v,w)^2 >= 0,  G_f(v,w) = Σ_x f(d(v,x)) f(d(w,x))   (Gram matrices; Schur product).
# For the formal array, G_f(v,w) = Σ_{i,j} p^h_{ij} f(i)f(j) (h=d(v,w)); with phi=u_2, psi=u_3 this is ∝ q^2_33 < 0.
# We report: K/n (normalised), per-class contributions, and the "required relative precision"
#   R = |K| / Σ_h k_h Σ_{ij} p^h_ij |phi(i)phi(j)| G_psi(h)^2   (first-order robust iff R stays bounded below).
import sympy as sp, mpmath as mp
from pk import setup, pij
mp.mp.dps=50; x=sp.symbols('x')
def data(D):
    a,b,c,v,minp=setup(D,D//2)
    roots=sorted([sp.Float(r,50) for r in sp.Poly(minp,x).nroots(n=50)],key=lambda r:-r)
    k=[sp.Poly(v[h],x).eval(D) for h in range(4)]
    u=[[mp.mpf(str(sp.Poly(v[h],x).eval(th)))/k[h] for h in range(4)] for th in roots]
    P,_=pij(D,D//2)
    p=lambda h,i,jj: mp.mpf(str(P[tuple(sorted((i,jj)))+(h,)])) if True else 0
    return k,u,p,roots
def gram(p,f,h): return sum(p(h,i,j)*f[i]*f[j] for i in range(4) for j in range(4))
def gram_abs(p,f,h): return sum(p(h,i,j)*abs(f[i]*f[j]) for i in range(4) for j in range(4))
for D in [16,64,256,1024,4096]:
    k,u,p,roots=data(D)
    phi,psi=u[2],u[3]
    G2=[gram(p,phi,h) for h in range(4)]; G3=[gram(p,psi,h) for h in range(4)]
    terms=[k[h]*G2[h]*G3[h]**2 for h in range(4)]
    K=sum(terms); absden=sum(k[h]*gram_abs(p,phi,h)*G3[h]**2 for h in range(4))
    # robust part: classes h=0,1 only ; non-robust: h=2,3 (G2 cancellation factor)
    canc=[ (abs(G2[h])/gram_abs(p,phi,h)) for h in range(4)]
    print(D,'K/(k-terms):',[f"{float(t/terms[0]):.4g}" for t in terms],' R=|K|/absden=',f"{float(abs(K)/absden):.4g}",
          ' G2 cancellation |G2(h)|/Σ|terms| per h:',[f"{float(cc):.3g}" for cc in canc])
