# [VER934-2] independent check of GEN_T §1-§2 formal claims, t=3..8 (new code).
from mpmath import mp, mpf, matrix, eigsy, sqrt, nstr
from fractions import Fraction as Fr
mp.dps=120
def array(t,D):
    b=[D]+[D-1]*(t-1)+[0]; c=[0]+[1]*(t-1)+[D/2]; a=[D-b[i]-c[i] for i in range(t+1)]
    k=[mpf(1)]
    for i in range(t): k.append(k[-1]*b[i]/c[i+1])
    return a,b,c,k
def spectrum(t,D):
    a,b,c,k=array(t,D); n=t+1
    S=matrix(n,n)
    for i in range(n):
        S[i,i]=a[i]
        if i+1<n: S[i,i+1]=S[i+1,i]=sqrt(b[i]*c[i+1])
    ev,_=eigsy(S); ev=[ev[i] for i in range(n)]
    def cosine(th):
        u=[mpf(1),th/D]
        for i in range(1,t): u.append((th*u[i]-c[i]*u[i-1]-a[i]*u[i])/b[i])
        return u
    N=sum(k); out=[]
    for th in ev:
        u=cosine(th); m=N/sum(k[d]*u[d]**2 for d in range(n)); out.append((th,u,m))
    return out,k,N
def Phi_fin(t,D,hcoef):
    out,k,N=spectrum(t,D); n=t+1
    th_s,us,ms=min(out,key=lambda z:abs(z[0]+D/2))
    hval=lambda x: sum(cf*x**p for p,cf in enumerate(hcoef))
    tot=0; mus=[]
    for th,u,m in out:
        q=(ms*ms/N)*sum(k[d]*us[d]**2*u[d] for d in range(n))   # Krein q^k_ss
        mus.append((th/D,m*q)); tot+=m*q*hval(th/D)
    return tot,mus,ms,us
def poly_mul(p,q):
    r=[0]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q): r[i+j]+=x*y
    return r
def h_t(t):
    p=[Fr(1),Fr(-1)]
    for _ in range(t-2): p=poly_mul(p,[Fr(1),Fr(1)])
    return poly_mul(p,[Fr(1,16),Fr(-1,2),Fr(1)])
D=mpf(2)**60
print("t | max rel err of moment formulas p=0..t+3 | Phi(h_t) vs -9*4^(t-2) | even-t Phi(u^t(1-u)) vs -6*4^(t-2) | mu(D), mu(-D/2) vs claims | min deg check")
for t in range(3,9):
    errs=[]
    for p in range(0,t+4):
        val,_,_,_=Phi_fin(t,D,[0]*p+[1])
        claim = mpf(4)**(2*t-1-p) if p<=t else mpf(2)**(2*t-1)+(-1)**(t+1)*mpf(2)**(3*t-2)*mpf(-0.5)**p
        errs.append(abs(val-claim)/abs(claim))
    ph,mus,ms,us=Phi_fin(t,D,[mpf(x.numerator)/x.denominator for x in h_t(t)])
    ev=None
    if t%2==0: ev,_,_,_=Phi_fin(t,D,[0]*t+[1,-1])
    muD=[m for x,m in mus if abs(x-1)<1e-6][0]; muS=[m for x,m in mus if abs(x+0.5)<1e-6][0]
    # nonnegativity of h_t on [-1,1] (sampled + factor argument) and min degree: Phi on deg<=t equals 4^(2t-1)h(1/4)
    hv=lambda x,cf: sum(float(c)*x**i for i,c in enumerate(cf))
    neg=min(hv(-1+2*i/20000,h_t(t)) for i in range(20001))
    print(t,"|",nstr(max(errs),3),"|",nstr(ph,10),"vs",-9*4**(t-2),"|",(nstr(ev,10)+" vs "+str(-6*4**(t-2))) if ev is not None else "-","|",
          nstr(muD,8),"vs",2**(2*t-1),";",nstr(muS,8),"vs",(-1)**(t+1)*2**(3*t-2),"| min h_t on grid",round(neg,12), "| m_s/2^(2t-1)=",nstr(ms/2**(2*t-1),6))
# Per-root formal: a_h, x(h), S_j (t=3..8), via exact intersection numbers at large D (Fractions)
def formal_root(t,Dv):
    Dv=Fr(Dv); b=[Dv]+[Dv-1]*(t-1)+[Fr(0)]; c=[Fr(0)]+[Fr(1)]*(t-1)+[Dv/2]; a=[Dv-b[i]-c[i] for i in range(t+1)]
    n=t+1; L=[[Fr(0)]*n for _ in range(n)]
    for j in range(n):
        L[j][j]=a[j]
        if j+1<n: L[j+1][j]=c[j+1]
        if j>=1: L[j-1][j]=b[j-1]
    mul=lambda v:[sum(L[r][s]*v[s] for s in range(n)) for r in range(n)]
    def Ai(i,vec):
        prev=None;cur=vec[:]
        for s in range(i):
            nx=mul(cur); nx=[(nx[r]-a[s]*cur[r]-(b[s-1]*prev[r] if s>=1 else 0))/c[s+1] for r in range(n)]; prev,cur=cur,nx
        return cur
    e=lambda q:[Fr(int(r==q)) for r in range(n)]
    k=[Fr(1)]
    for i in range(t): k.append(k[-1]*b[i]/c[i+1])
    p=[[Ai(i,e(j)) for j in range(n)] for i in range(n)]
    sc=Dv**(t-1)
    aa=[p[t-1][t-1][h]/sc for h in range(n)]
    kap=[ki/sc for ki in k]
    x=[9*aa[h]-3*kap[t-1]-2*kap[t-1]+kap[t] for h in range(n)]
    psi=[Fr(-1,2)**d for d in range(n)]
    G=[sum(psi[i]*psi[j]*p[i][j][h] for i in range(n) for j in range(n)) for h in range(n)]
    S=[];w=e(0)
    for j in range(t+2):
        S.append(sum(w[h]*k[h]*x[h]**2 for h in range(n))/Dv**j); w=mul(w)
    Sg=[];w=e(0)
    for j in range(t+2):
        Sg.append(sum(w[h]*k[h]*G[h]**2 for h in range(n))*4**t*4**t/Dv**(j+2*t-2)); w=mul(w)
    return aa,x,S,Sg
print("\nper-root formal (D=2^30): a_h vs 1/3+(2/3)(-1/2)^h ; x(h) vs 6(-1/2)^h ; S_j vs 36*4^-j (j<=t), 90*4^-t ; and S_j computed from true G_psi")
for t in range(3,9):
    aa,x,S,Sg=formal_root(t,2**30)
    ea=max(abs(float(aa[h])-(1/3+(2/3)*(-0.5)**h)) for h in range(t+1))
    ex=max(abs(float(x[h])-6*(-0.5)**h) for h in range(t+1))
    claimS=[36*4.0**-j for j in range(t+1)]+[90*4.0**-t]
    eS=max(abs(float(S[j])-claimS[j])/claimS[j] for j in range(t+2))
    eSg=max(abs(float(Sg[j])-claimS[j])/claimS[j] for j in range(t+2))
    print(t,"max|a err|",f"{ea:.2e}","max|x err|",f"{ex:.2e}","max rel S err (x-def)",f"{eS:.2e}","(true G)",f"{eSg:.2e}")
