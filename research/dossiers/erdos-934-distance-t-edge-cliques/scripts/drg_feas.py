# Feasibility (multiplicity integrality) of DRG intersection arrays {D,D-1,D-1;1,1,c3} (t=3 local-extremal pattern; c3=D/2 gives 3/2 D^3 edges asymptotically)
import numpy as np, sys
def mults(b,c):
    d=len(b); k=b[0]
    a=[0]+[k-b[i]-c[i-1] for i in range(1,d)]+[k-c[-1]]
    # tridiagonal L
    L=np.zeros((d+1,d+1))
    for i in range(d+1):
        L[i,i]=a[i]
        if i<d: L[i,i+1]=b[i]
        if i>0: L[i,i-1]=c[i-1]
    ev=np.sort(np.linalg.eigvals(L).real)[::-1]
    # k_i
    kk=[1]
    for i in range(d): kk.append(kk[-1]*b[i]/c[i])
    n=sum(kk)
    out=[]
    for th in ev:
        u=[1.0,th/k]
        for i in range(1,d):
            u.append(((th-a[i])*u[i]-c[i-1]*u[i-1])/b[i])
        m=n/sum(kk[i]*u[i]**2 for i in range(d+1))
        out.append((th,m))
    return n,out
if __name__=="__main__":
    for D in range(3,61):
      for c3 in sorted(set([D//2,(D+1)//2,2,3])):
          if c3<1 or c3>D: continue
          b=[D,D-1,D-1]; c=[1,1,c3]
          n,o=mults(b,c)
          if abs(n-round(n))>1e-9: continue
          ok=all(abs(m-round(m))<1e-6 for th,m in o)
          edges=n*D/2
          if ok: print('D',D,'c3',c3,'n',round(n),'edges',edges,'ratio',edges/D**3,[(round(th,4),round(m)) for th,m in o])
