# Formal array for general t: {D, D-1,...,D-1 ; 1,...,1, D/2} (diameter t). Krein masses mu_k = m_k q^k_{ss}
# where s = eigenvalue ~ -D/2 with cosine ~ (-1/2)^d.  Phi_t(h) = sum_k mu_k h(theta_k/D).
import mpmath as mp
mp.mp.dps=120
def data(t,D):
    D=mp.mpf(D)
    b=[D]+[D-1]*(t-1); c=[1]*(t-1)+[D/2]
    a=[mp.mpf(0)]*t+[D-c[-1]]
    L=mp.matrix(t+1,t+1)
    for i in range(t+1):
        L[i,i]=a[i]
        if i<t: L[i,i+1]=b[i]
        if i>0: L[i,i-1]=c[i-1]
    ev=mp.eig(L,left=False,right=False)
    ev=sorted([mp.re(e) for e in ev],reverse=True)
    k=[mp.mpf(1)]
    for i in range(t): k.append(k[-1]*b[i]/c[i])
    n=sum(k)
    U=[];m=[]
    for th in ev:
        u=[mp.mpf(1),th/D]
        for i in range(1,t): u.append(((th-a[i])*u[i]-c[i-1]*u[i-1])/b[i])
        U.append(u); m.append(n/sum(k[i]*u[i]**2 for i in range(t+1)))
    s=t  # most negative eigenvalue (sorted desc)
    mu=[m[kk]*m[s]**2/n*sum(k[l]*U[s][l]**2*U[kk][l] for l in range(t+1)) for kk in range(t+1)]
    return ev,m,mu,U,k,n
if __name__=="__main__":
    for t in [3,4,5,6]:
        print("t=",t)
        for e in [12,20,30]:
            D=2**e
            ev,m,mu,U,k,n=data(t,D)
            print(f"  D=2^{e}: theta/D",[mp.nstr(x/D,6) for x in ev]," cos_s",[mp.nstr(x,5) for x in U[t]])
            print("     mult/D^(t-1)",[mp.nstr(x/mp.mpf(D)**(t-1),6) for x in m]," mu",[mp.nstr(x,8) for x in mu])
            print("     Phi(u^p) p=0..7:",[mp.nstr(sum(mu[i]*(ev[i]/D)**p for i in range(t+1)),8) for p in range(8)])
