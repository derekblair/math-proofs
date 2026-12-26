# Spectral tests on O4, truncated Witt, PG(2,q):
# (a) Dimension bound (GLOBAL_S Thm D): #eigenvalues with |θ|>=αΔ  <=  ||A2uniq||_F^2 / (α²Δ² - Δ - ||M'||_op)^2   (when denominator >0)
# (b) distance-Gram Krein functional K = Σ_{v,w} G_u2(v,w) G_u3(v,w)^2 >= 0 (any graph), with u_k the formal standard
#     sequences of {Δ,Δ-1,Δ-1;1,1,Δ/2}; compared with the formal value n Σ_h k_h G2(h)G3(h)^2 (negative for Δ>=8).
import numpy as np, sympy as sp, graphs as g
x=sp.symbols('x')
def formal_u(D):
    c3=sp.Rational(D,2); b=[D,D-1,D-1,0]; c=[0,1,1,c3]; a=[D-b[i]-c[i] for i in range(4)]
    v=[sp.Integer(1),x]
    for i in range(1,3): v.append(sp.expand((x*v[i]-b[i-1]*v[i-1]-a[i]*v[i])/c[i+1]))
    minp=sp.expand(x*v[3]-b[2]*v[2]-a[3]*v[3])
    th=sorted([complex(r).real for r in sp.Poly(minp,x).nroots(n=30)],reverse=True)
    k=[float(sp.Poly(v[h],x).eval(D)) for h in range(4)]
    u=[[float(sp.Poly(v[h],x).eval(t))/k[h] for h in range(4)] for t in th]
    return th,k,u
def dist(adj):
    n=len(adj); M=np.full((n,n),99,dtype=int)
    for s in range(n):
        d=g.bfs(adj,[s]); M[s]=[min(z,99) for z in d]
    return M
def analyse(name,adj):
    n=len(adj); A=np.zeros((n,n))
    for i in range(n):
        for j in adj[i]: A[i,j]=1
    D=int(A.sum(1).max()); ev=np.linalg.eigvalsh(A)
    A2=A@A; off=A2-np.diag(np.diag(A2))
    uniqF=float((off==1).sum()); Mp=np.where(off>=2,off,0); Mop=float(np.abs(np.linalg.eigvalsh(Mp)).max()) if Mp.any() else 0.0
    out=[]
    for al in (0.5,0.75,1.0):
        cnt=int((np.abs(ev)>=al*D-1e-9).sum()); den=al*al*D*D-D-Mop
        out.append((al,cnt, round(uniqF/den**2,2) if den>0 else None))
    th,k,u=formal_u(D); M=dist(adj)
    def F(f): 
        T=np.zeros((n,n))
        for h in range(4): T[M==h]=f[h]
        return T
    F2,F3=F(u[2]),F(u[3]); G2=F2@F2.T; G3=F3@F3.T
    K=float((G2*G3*G3).sum())
    print(f"{name}: n={n} Δ={D} spectrum(rounded,unique)={sorted(set(np.round(ev,3)))[:6]}..{sorted(set(np.round(ev,3)))[-3:]}  ||M'||={Mop:.2f}")
    print(f"   (α, #|θ|>=αΔ, bound) {out};  distance-Gram Krein K/n = {K/n:.5g} (>=0 as it must be)")
for name,adj in [('O4',g.kneser(7,3)),('PG(2,3)',g.pg2_incidence(3)),('PG(2,5)',g.pg2_incidence(5)),('PG(2,7)',g.pg2_incidence(7)),('Witt',g.witt_truncated())]:
    analyse(name,adj)
