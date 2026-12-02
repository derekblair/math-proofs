from math import comb
from fractions import Fraction

def exact(L,d,k):
    a=L-d-1
    m=2*d-1
    tot=p=prev=q=0
    for i in range(k+1):
        for j in range(k+1):
            w=comb(a+i,i)*comb(a+k-j,k-j)
            b=comb(m+j+k-i,k-i)
            tot+=w*comb(m+j,j)*b
            p+=w*comb(m-d+j,j)*b
            prev+=w*comb(m-d+1+j,j)*b
            q+=w*comb(m+j+k-i,m)
    return tuple(1-Fraction(u,tot) for u in (p,prev,q))

for d,ell in [(1,Fraction(3,5)),(2,Fraction(5,12)),(13,Fraction(1,12))]:
    r=1-ell
    lim=(1-r**d,1-r**(d-1),1-r**(2*d)*(1+2*d*(1-r)))
    errors=[]
    for L in (60,120,240):
        k=round(ell*L)
        vals=exact(L,d,k)
        errors.append(max(abs(x-y) for x,y in zip(vals,lim)))
        print('d',d,'lambda',ell,'L',L,'k',k,'max discrepancy',float(errors[-1]))
    assert errors[2]<errors[1]<errors[0] and errors[2]<Fraction(1,20)

def asym(N,u,d1,d2,k,ell):
    a=u-1
    b=N-u-d1-d2
    m=d1+d2-1
    T=X=Xp=Y=Yp=Q=0
    for i in range(ell+1):
        for j in range(k+1):
            w=comb(a+i,i)*comb(b+k-j,k-j)
            y=ell-i
            jy=comb(m+j+y,y)
            jx=comb(m+j+y,j)
            T+=w*comb(m+j,j)*jy
            X+=w*comb(m-d1+j,j)*jy
            Xp+=w*comb(m-d1+1+j,j)*jy
            Y+=w*comb(m-d2+y,y)*jx
            Yp+=w*comb(m-d2+1+y,y)*jx
            Q+=w*comb(m+j+y,m)
    return tuple(1-Fraction(e,T) for e in (X,Xp,Y,Yp,Q))

for A,K,J in [(Fraction(3,8),Fraction(2,5),Fraction(1,5)),
              (Fraction(1,2),Fraction(1,2),Fraction(1,2)),
              (Fraction(3,8),Fraction(5,8),Fraction(1,2))]:
    B=1-A
    c=(A+J)/(1+K+J)
    rho=A/c-K/(1-c)
    errors=[]
    for N in (40,80,160):
        vals=asym(N,round(A*N),1,2,round(K*N),round(J*N))
        if rho>0:
            alpha=K/((1-c)*rho)
            beta=J/(c*rho)
            r1,r2=1/(1+alpha),1/(1+beta)
            lim=(1-r1,0,1-r2**2,1-r2,
                 1-(alpha*r2**3-beta*r1**3)/(alpha-beta))
            errors.append(max(abs(x-y) for x,y in zip(vals,lim)))
        else:
            errors.append(1-vals[-1])
        print('asymmetric rho',rho,'N',N,'discrepancy',float(errors[-1]))
    assert errors[2]<errors[1]<errors[0]
