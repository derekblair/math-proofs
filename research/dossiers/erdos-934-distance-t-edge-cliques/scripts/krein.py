import numpy as np
from drg_feas import mults
def data(D,c3):
    b=[D,D-1,D-1]; c=[1,1,c3]; d=3; k=D
    a=[0]+[k-b[i]-c[i-1] for i in range(1,d)]+[k-c[-1]]
    n,o=mults(b,c)
    kk=[1]
    for i in range(d): kk.append(kk[-1]*b[i]/c[i])
    U=[]
    for th,m in o:
        u=[1.0,th/k]
        for i in range(1,d): u.append(((th-a[i])*u[i]-c[i-1]*u[i-1])/b[i])
        U.append(u)
    return n,o,kk,U
for D in [4,8,16,64,256,1024]:
    n,o,kk,U=data(D,D//2)
    ms=[m for th,m in o]; i=3  # index of most negative eigenvalue (sorted desc)
    q=[ms[i]*ms[i]/n*sum(kk[l]*U[i][l]*U[i][l]*U[kx][l] for l in range(4)) for kx in range(4)]
    print(D,'theta_i',round(o[i][0],3),'m_i',round(ms[i],2),'q^k_ii',[round(x,3) for x in q],'abs bound m(m+1)/2',round(ms[i]*(ms[i]+1)/2,1),'sum m_k with q>0',round(sum(ms[k] for k in range(4) if q[k]>1e-9),1))
