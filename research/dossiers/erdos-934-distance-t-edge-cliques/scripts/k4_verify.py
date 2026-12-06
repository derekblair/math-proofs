# Independent check of Neon E934-4's Θ(1)-robust test.
#   h(u)=(1-u^2)(u-1/4)^2 >= 0 on [-1,1]  =>  M=h(A/Δ) PSD for any graph with max degree <= Δ.
#   psi(d)=(-1/2)^d (d<=3), G_psi Gram  =>  K4 = Σ_{v,w} G_psi(v,w)^2 M(v,w) >= 0 in ANY graph.
# Formal array {Δ,Δ-1,Δ-1;1,1,Δ/2}: exact rational K4/n via walk recurrence and p^h_ij.
import sympy as sp, numpy as np, graphs as g
from pk import setup, pij
from fractions import Fraction as Fr
cj=[Fr(1,16),Fr(-1,2),Fr(15,16),Fr(1,2),Fr(-1)]
psi=[Fr(1),Fr(-1,2),Fr(1,4),Fr(-1,8)]
def formal(D):
    a,b,c,v,_=setup(D,D//2); P,_=pij(D,D//2)
    k=[int(sp.Poly(v[h],sp.symbols('x')).eval(D)) for h in range(4)]
    p=lambda h,i,j: Fr(str(P[tuple(sorted((i,j)))+(h,)]))
    W=[[Fr(1),0,0,0]]
    for _ in range(4):
        w=W[-1]; W.append([ (c[h]*w[h-1] if h>0 else 0)+a[h]*w[h]+(b[h]*w[h+1] if h<3 else 0) for h in range(4)])
    G=[sum(p(h,i,j)*psi[i]*psi[j] for i in range(4) for j in range(4)) for h in range(4)]
    Ga=[sum(p(h,i,j)*abs(psi[i]*psi[j]) for i in range(4) for j in range(4)) for h in range(4)]
    K=sum(k[h]*G[h]**2*sum(cj[j]*Fr(W[j][h])/Fr(D)**j for j in range(5)) for h in range(4))
    den_walk=sum(k[h]*G[h]**2*sum(abs(cj[j])*Fr(W[j][h])/Fr(D)**j for j in range(5)) for h in range(4))
    den_full=sum(k[h]*Ga[h]**2*sum(abs(cj[j])*Fr(W[j][h])/Fr(D)**j for j in range(5)) for h in range(4))
    return K, K/den_walk, K/den_full, [float(G[h]/Ga[h]) for h in range(4)]
print("Formal array: Δ, K4/(nΔ^4), K4/den_walk, K4/den_full, G/G_abs per class")
for D in [8,16,64,256,1024,4096,16384]:
    K,rw,rf,cr=formal(D)
    print(D, f"{float(K/Fr(D)**4):.6e}", f"{float(rw):.5f}", f"{float(rf):.5f}", [f"{z:.3f}" for z in cr])
print("limit claims: -81/262144 =",-81/262144,", R_walk->-0.12, R_full->-81/5491 =",-81/5491)
def graphK(name,adj):
    n=len(adj); A=np.zeros((n,n))
    for i in range(n):
        for j in adj[i]: A[i,j]=1
    D=A.sum(1).max(); B=A/D; I=np.eye(n)
    M=(I-B@B)@(B-I/4)@(B-I/4)
    Dm=np.full((n,n),99)
    for s in range(n): Dm[s]=[min(z,99) for z in g.bfs(adj,[s])]
    F=np.zeros((n,n))
    for h in range(4): F[Dm==h]=float(psi[h])
    Gp=F@F.T; K=float((Gp*Gp*M).sum())
    print(f"{name}: n={n} Δ={int(D)} K4/(nΔ^4)={K/n/D**4:.4e} λmin(M)={np.linalg.eigvalsh(M).min():.2e}  (must be >=0)")
for name,adj in [('O4',g.kneser(7,3)),('PG(2,3)',g.pg2_incidence(3)),('PG(2,5)',g.pg2_incidence(5)),('PG(2,7)',g.pg2_incidence(7)),('Witt',g.witt_truncated())]:
    graphK(name,adj)
