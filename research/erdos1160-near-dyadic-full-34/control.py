"""Complete near-dyadic finite row a=34."""
from functools import cache
from math import prod,comb
@cache
def gl(d):
    return prod(2**d-2**i for i in range(d))
@cache
def gauss4(s):
    return prod(2**s-2**i for i in range(4))//gl(4)
@cache
def good(k,l,e):
    # k: Frattini rank. l: central kernel dimension. e: inflation kernel upper.
    N=k*(k+1)//2
    if not k or N<=e:return 0
    U=2**(l*N)
    polarity=(2**k-1)*(1+(2**l-1)*(2**(k-1)-1))*2**(l*(N-k+1))
    dependence=(2**l-1)*2**((l-1)*N+e)
    return max(0,U-polarity-dependence)
@cache
def gauss(d,k):
    return prod(2**d-2**i for i in range(k))//gl(k)
@cache
def alt_orbit(d,r):
    t=r//2
    sp=2**(t*t)*prod(2**(2*i)-1 for i in range(1,t+1))
    return gauss(d,r)*gl(r)//sp
@cache
def alpha(d,c,kind):
    G=gl(d)
    if kind==1: # all squares
        return min(2*G,7*(G//gauss(d,c)))
    if not kind:return 2*G
    r=min(alt_orbit(d,j) for j in range(2,d+1,2))
    F=min(2*G, 8*(2**min(c,d*(d-1)//2)-1)*(G//r))
    if kind>=3:
        q=gauss(d,2)
        F=min(F,7*(G//q))
        if kind==3:F=min(F,13*(G//(3*q))) # line inside W
        if kind==4:F=min(F,34*(G//((2**d-4)*q))) # line outside W
    return F
def funded(b,d,c,kind):
    k,_=dyadic_parameters(b+4)
    z=b-d
    pool=good(d,4,c)
    if b==32 and d in (9,10):
        z=14
        pool-=15*2**(4*d*(d+1)//2+(b-d)-d*(d-1)//2)
    K=(2 if d==k else 1)*gl(4)*gauss4(z+4)*alpha(d,c,kind)*(2**(b-d+1)+3)
    return pool>=2**(4*c)*K

def core_types_remaining(b,d):
    if b==d:
        return int(not funded(b,d,0,0))
    N=d*(d+1)//2
    e=b-d
    A=3*(d//2+1)
    U=0
    for c in range(1,min(e,N)+1):
        s=e-c
        C=c*(c-1)//2
        F=A*2**((c-1)*N-C)
        X=N+min(C,d*(c-1))
        def term(kind,g):
            return 0 if funded(b,d,c,kind) else 2**(s*X+g*s*(s-1)//2)
        if c<=d: # The square subspace has dimension d.
            U+=term(1,0 if c==1 else c)
        if d==1:
            continue # all quadratic forms are squares
        if c==1:
            U+=F*term(2,0)
        elif c!=2:
            U+=F*term(2,d)
        else:
            T=F*term(2,d)
            # One initial isotype for each split of the common factor line.
            R=F*term(2,min(c,d))+term(3,d)
            if d>=3:R+=term(4,d)
            U+=min(T,R)
    return U

def dyadic_parameters(m):
    z=(-3,-2,-1)[m%3];l=(m-z)//3;k=m-l
    return k,l
@cache
def gaussian(n,k,q=2):
    if k<0 or k>n:return 0
    if k==0 or k==n:return 1
    return gaussian(n-1,k-1,q)+q**k*gaussian(n-1,k,q)
@cache
def count(k,non):
    if k<0:return 0
    answer=0
    for s in range(k+1):
        for t in range((k-s)//2+1):
            w=k-s-2*t
            for y in range(w//2+1):
                x=w-2*y; c=s+x
                if t==0 or t+y==1:continue
                for rr in (range(s//2+1) if non else (0,)):
                    D=1 if non else 2
                    B=2*t+1-D*t
                    A=D*(s*t+t*(t+1)//2)
                    E=x*(s*(s+1)//2+t*t)+y*A
                    E+=s*comb(x,2)+D*(s+t)*comb(y,2)+D*t*x*y
                    U=0
                    if x:
                        fix=E-(x-1)*s-D*y*t
                        if not non or rr==0:
                            m0=s*(s+1)//2+t*t
                            U+=gaussian(x+y-1,x-1,2**B)*min(2**m0,3*(s//2+1)*((2**(t*t)) if non else (t+1)))*2**(fix-m0)
                        else:
                            f=s-2*rr
                            P=f*(f+1)//2
                            U+=gaussian(x+y-1,x-1,2**B)*min(2**P,3*(f//2+1))*2**(fix-P)
                    if x and (not non or rr<=1) and ((t==1 and y==1) or y==0) and x+y>=2:
                        f=s-2*rr
                        m0=s*(s+1)//2+t*t
                        m1=s*t+t*(t+1)//2
                        @cache
                        def suffix(n,y,m,v):
                            if n==0:return 2**(D*v*y)
                            if not y:return 2**(n*m+s*comb(n,2))
                            return 2**m*suffix(n-1,y,m+s,v+1)+2**(D*v)*suffix(n,0,m+3,v)
                        @cache
                        def mixed(n,y,ell,m,v):
                            raw=suffix(n,y,m,v)
                            if not ell:return raw
                            N=ell*(ell+1)//2
                            h=s-ell-rr
                            out=0
                            if n:
                                out+=3*(ell//2+1)*2**(m-N)*suffix(n-1,y,m,v+1)
                                out+=2**(m-N-ell*h)*sum(gaussian(h,r)*mixed(n-1,y,max(0,ell-r-int(non)),m+(s-ell if r else s),v+1) for r in range(min(ell,h)+1))
                            if y:
                                out+=2**(D*(v-ell))*sum(gaussian(D,r)*mixed(n,0,ell-r,m+3,v) for r in range(min(D,ell)+1))
                            return min(raw,out or raw)
                        n=x-1
                        high=0
                        if f>=4 and n:
                            A0=f*(f-1)//2
                            lowalts=sum(1 if j==0 else alt_orbit(f,2*j) for j in range(3))
                            high+=2**(m0-1)*suffix(n-1,y,m0-2,m1)
                            high+=2**(m0-A0)*lowalts*suffix(n-1,y,m0,m1)
                        H=2**(m0-f*(f+1)//2) if non else (t+1)
                        costs=0
                        for j in range(f//2+1):
                            prob=mixed(n,y,max(0,f-rr-2*j-1-int(non)),m0,m1)
                            if j>=2:
                                r=s-2*j
                                reg=2**m1 if non else min(2**(2*m1),60*min(2**(2*r),16))
                                sing=2**s-1 if non else min(3*(2**s-1),9*min(2**r,3))
                                def afterW(singular):
                                    m=m0-1+int(singular)
                                    if not n:return 1
                                    A0=f*(f-1)//2
                                    P0=f*(f+1)//2
                                    lowalts=sum(1 if j0==0 else alt_orbit(f,2*j0) for j0 in range(3))
                                    bound=2**(m0-1)*suffix(n-1,0,m-1,m1)
                                    bound+=2**(m0-A0)*lowalts*suffix(n-1,0,m+1,m1)
                                    bound+=2**(m0-P0)*suffix(n-1,0,m0+(s-f)+1,m1)
                                    if singular:
                                        bound+=2**(m0-1)*suffix(n-1,0,m+1,m1)
                                    return min(bound,suffix(n,0,m,m1))
                                highj=high
                                if n>=2:
                                    low6=sum(1 if q0==0 else alt_orbit(f,2*q0) for q0 in range(4))
                                    rawgood=suffix(n-1,y,m0-2,m1)
                                    third=0
                                    if y:
                                        third+=2**(D*m1)*suffix(n-1,0,m0-2,m1)+(2**s-1)*(1 if non else 3)*suffix(n-1,0,m0-1,m1)
                                    third+=2**(m0-2)*suffix(n-2,y,m0-3,m1)
                                    third+=2**(m0-A0)*low6*suffix(n-2,y,m0+1,m1+1)
                                    loex=2**(m0-A0)*lowalts*suffix(n-1,y,m0-1,m1)
                                    if j==2:loex+=210*2**(m0-f*(f+1)//2)*suffix(n-1,y,m0,m1)
                                    highj=min(high,2**(m0-1)*min(rawgood,third)+loex)
                                now=highj+y*(reg*afterW(False)+sing*afterW(True))
                                prob=min(prob,now)
                            costs+=(2 if j==0 else 3)*H*prob
                        U=min(U,costs)
                    if y:
                        moving=E+B*x-2*t*x-D*(s+t)*(y-1)
                        singular=(2**s-1)*((2**t-1) if non else (4**t-1))
                        first=2**A
                        sing=singular
                        if t==1:
                            first=min(first,(12 if rr==1 else 1340) if non and rr else 20)
                            sing=min(sing,(3 if rr==1 else 30) if non and rr else 3)
                        R=first*2**(moving-x-A)
                        S=sing*2**(moving-A)
                        W=R+S
                        if t==1 and x and y==1:
                            u=max(0,s-2*rr-(1 if non else 2))
                            v=max(0,s-2*rr-1)
                            C=3*(u//2+1)
                            D0=3*(v//2+1)
                            V=first*C*2**(moving-x-A-u*(u+1)//2)+sing*D0*2**(moving-A-v*(v+1)//2)
                            @cache
                            def tail(rem,ell,m,allow):
                                if not rem:return 1
                                raw=2**(rem*m+s*comb(rem,2))
                                if not ell or not allow:return raw
                                P=ell*(ell+1)//2
                                h=s-ell-(rr if non else 0)
                                gr=3*(ell//2+1)*2**(rem*m+s*comb(rem-1,2)-P)
                                bad=sum(gaussian(h,r)*tail(rem-1,max(0,ell-r-int(non)),m+(s-ell if r else s),True)
                                         for r in range(min(h,ell)+1))
                                if ell>=4 and rem>=2:
                                    j=rem-2
                                    lowalt=sum(1 if r==0 else alt_orbit(ell,2*r) for r in range(3))
                                    choices=2**(m-1)
                                    exceptional=min(choices,2**max(0,m-ell*(ell-1)//2)*lowalt)
                                    dependent=2**(m-P)
                                    suffix=choices*2**(j*(m-2)+s*comb(j,2))
                                    suffix+=exceptional*2**(j*m+s*comb(j,2))
                                    suffix+=dependent*2**(j*(m+s-ell-1)+s*comb(j,2))
                                    high=3*(ell//2-1)*2**(m-P)*suffix
                                    lowq=0
                                    for support,loss in ((1,0),(2,0),(2,1),(3,1)):
                                        rad=max(0,ell-support)
                                        qtail=sum(gaussian(h,r)*tail(rem-1,max(0,rad-r-int(non)),m-loss,True)
                                                  for r in range(min(rad,h)+1))
                                        lowq+=2**(m-P-rad*h)*qtail
                                    raw=min(raw,high+lowq+2**(m-P-ell*h)*bad)
                                return min(raw,gr+2**(m-P-ell*h)*bad)
                            m0=s*(s+1)//2+t*t
                            V=min(V,first*tail(x,u,m0,True)+sing*tail(x,v,m0+1,True))
                            W=min(W,V)
                        allfirst=min(2**A,16) if non and rr==1 and t==1 else first
                        U+=gaussian(x+y-1,x,2**B)*min(allfirst*2**(moving-A),W)
                    if not (x+y):
                        U=1
                    if non:
                        Rr=rr*(s-rr)
                        loss=sum(max(0,Rr-i) for i in range(x))
                        U=(U*2**(s*x+2*t*y+c))//2**loss
                    answer+=U
    return answer

a=34
b=a-2
L=sum(core_types_remaining(b,d)*(2**(2*d)+2**d*(2**(b-d)+1))
      for d in range(1,b+1))
for d in (9,10):
 e=b-d;N=d*(d+1)//2
 L+=sum(2**(delta*N+d*comb(delta,2)+(e-delta)*(N+d*delta)) for delta in range(e-14))*(2**(2*d)+2**d*(2**e+1))
k,l=dyadic_parameters(a+2)
Y=good(k,l,0)
Z=gl(k)*gl(l)
U=count(a,False)+count(a-1,True)
assert Y>=4*L*Z and Y>=4*U*Z
print("RESERVOIR-FULL",a,(Y//Z).bit_length()-1,L.bit_length(),U.bit_length())
print("NEAR-DYADIC-FULL-A34-EXACT-PASS")
