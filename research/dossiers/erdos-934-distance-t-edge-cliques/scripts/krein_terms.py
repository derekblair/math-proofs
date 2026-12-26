# Robustness probe of the Krein violation q^2_{33}<0 for {D,D-1,D-1;1,1,D/2}:
# sign of q^k_ij = sign of S = sum_h k_h u_i(h)u_j(h)u_k(h)  (u = standard sequences).
# Report S, the largest |term|, and S/max|term| (if this ratio -> 0 the violation is a cancellation-level effect).
import sympy as sp, mpmath as mp
from pk import setup
mp.mp.dps=60; x=sp.symbols('x')
def run(D):
    a,b,c,v,minp=setup(D,D//2)
    roots=sorted([sp.Float(r,60) for r in sp.Poly(minp,x).nroots(n=60)],key=lambda r:-r)
    k=[sp.Poly(v[i],x).eval(D) for i in range(4)]
    u=[[mp.mpf(str(sp.Poly(v[h],x).eval(th)))/k[h] for h in range(4)] for th in roots]
    terms=[k[h]*u[3][h]**2*u[2][h] for h in range(4)]
    S=sum(terms); M=max(abs(t) for t in terms)
    return [float(r) for r in roots],[float(t) for t in terms],float(S),float(S/M)
for D in [8,16,64,256,1024,4096,16384,65536,2**20]:
    r,t,S,rat=run(D); print(D,'theta',[round(z,3) for z in r],'terms',[f"{z:.4g}" for z in t],'S',f"{S:.4g}",'S/max',f"{rat:.4g}")
