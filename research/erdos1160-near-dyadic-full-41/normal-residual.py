"""Normal residual at a=41, with combined two-step fixed-first bounds."""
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
    if b==33 and d in (9,10):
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
def kpair(n):
    I=[0]*(n//2+1)
    for d in range(1,n//2+1):
        I[d]=(2**d-sum(j*I[j] for j in range(1,d) if d%j==0))//d
    D=[1]+[0]*n
    for a in range(1,n+1):
        mul=1 if a%2 else 1+sum(I[d] for d in range(1,a//2+1) if (a//2)%d==0)
        old=D
        D=[sum(comb(mul+i-1,i)*old[k-i*a] for i in range(k//a+1)) for k in range(n+1)]
    return D[n]
@cache
def pencilr(n):
    I=[0]*(n//2+1)
    for d in range(1,n//2+1):
        I[d]=(2**d-sum(j*I[j] for j in range(1,d) if d%j==0))//d
    D=[{} for i in range(n+1)];D[0][0,0,0]=1
    def add(dim,r0,r1,r2,mul=1):
        old=[a.copy() for a in D]
        for j in range(dim,n+1):
            for k in range(1,j//dim+1):
                c=comb(mul+k-1,k)
                for (a,b,d),w in old[j-k*dim].items():
                    u=(a+k*r0,b+k*r1,d+k*r2)
                    D[j][u]=D[j].get(u,0)+c*w
    for j in range(1,n+1,2):add(j,j-1,j-1,j-1)
    for j in range(2,n+1,2):
        add(j,j-2,j,j);add(j,j,j-2,j);add(j,j,j,j-2)
        d=sum(I[k] for k in range(2,j//2+1) if j//2%k==0)
        if d:add(j,j,j,j,d)
    assert sum(D[n].values())==kpair(n)
    return D[n]
@cache
def pencilz(n):
    I=[0]*(n//2+1)
    for d in range(1,n//2+1):
        I[d]=(2**d-sum(j*I[j] for j in range(1,d) if d%j==0))//d
    D=[{} for i in range(n+1)];D[0][0,0,0,0]=1
    def add(dim,r0,r1,r2,mul=1,rad0=0):
        old=[a.copy() for a in D]
        for j in range(dim,n+1):
            for k in range(1,j//dim+1):
                c=comb(mul+k-1,k)
                for (a,b,d,z),w in old[j-k*dim].items():
                    u=(a+k*r0,b+k*r1,d+k*r2,z+k*rad0)
                    D[j][u]=D[j].get(u,0)+c*w
    for j in range(1,n+1,2):add(j,j-1,j-1,j-1,rad0=int(j==1))
    for j in range(2,n+1,2):
        add(j,j-2,j,j);add(j,j,j-2,j);add(j,j,j,j-2)
        d=sum(I[k] for k in range(2,j//2+1) if j//2%k==0)
        if d:add(j,j,j,j,d)
    assert sum(D[n].values())==kpair(n)
    return D[n]



from fractions import Fraction
@cache
def invsym(m,q):
    return q**comb(m+1,2)-sum(gaussian(m,r,q)*invsym(r,q) for r in range(m))
@cache
def shear_moment(e,m,q):
    if not e or not m:return Fraction(1)
    return sum(Fraction(gaussian(m,r,q)*invsym(r,q),q**comb(m+1,2))*q**(2*(m-r))*shear_moment(e-1,m-r,q) for r in range(m+1))
@cache
def reg_label(d,e,m):
    if not m:return 1
    q=1<<d
    if e==1:return 2*q+1+(m>=2)
    exact=q**(2*e*m)*shear_moment(e,m,q)
    assert exact.denominator==1
    single=q**e*(q**(2*e)+q**(e-1)*(q**e-1))
    return min(int(exact),comb(single+m-1,m))
def singular_label(k):
    return (3*k+4)*2**(2*k)
@cache
def pencilq(n):
    I=[0]*(n//2+1)
    for d in range(1,n//2+1):
        I[d]=(2**d-sum(j*I[j] for j in range(1,d) if d%j==0))//d
    D=[{} for i in range(n+1)];D[0][0,0,0,0]=1
    def add(dim,r0,r1,r2,weights,rad0=0):
        old=[a.copy() for a in D]
        for j in range(dim,n+1):
            for k in range(1,j//dim+1):
                c=weights[k]
                for (a,b,d,z),w in old[j-k*dim].items():
                    u=(a+k*r0,b+k*r1,d+k*r2,z+k*rad0)
                    D[j][u]=D[j].get(u,0)+c*w
    for j in range(1,n+1,2):
        c=1 if j==1 else singular_label((j-1)//2)
        add(j,j-1,j-1,j-1,[comb(c+k-1,k) for k in range(n//j+1)],int(j==1))
    for j in range(2,n+1,2):
        W=[reg_label(1,j//2,k) for k in range(n//j+1)]
        add(j,j-2,j,j,W);add(j,j,j-2,j,W);add(j,j,j,j-2,W)
        for d in range(2,j//2+1):
            if (j//2)%d or not I[d]:continue
            W=[reg_label(d,j//(2*d),k) for k in range(n//j+1)]
            for p in range(I[d]):add(j,j,j,j,W)
    return {k:v*sum(gaussian(2,r) for r in range(min(2,k[3])+1)) for k,v in D[n].items()}
@cache
def pqtotal(s):
    return min(sum(pencilq(s).values()),kpair(s)*2**(2*s))
@cache
def tauprofile(j,m,s):
    if not j:return (1,)*(m//2+1)
    old=tauprofile(j-1,m+s,s)
    a=[0]*(m//2+1)
    best=0
    for r in range(m//2,-1,-1):
        x=(2**(m-r)-2**r)*old[r]
        if r:x+=(2**r-1)*old[r-1]
        best=max(best,x)
        a[r]=best
    return tuple(a)
def tauraw(j,m,R,s):
    a=tauprofile(j,m,s)
    return a[R] if R<len(a) else 0
@cache
def taumix(j,y,m,v,s):
    if not y:return tauprofile(j,m,s)
    if not j:return (2**v,)*(m//2+1)
    old=taumix(j-1,1,m+s,v+1,s)
    moved=tauprofile(j,m+3,s)
    a=[0]*(m//2+1)
    best=0
    for r in range(m//2,-1,-1):
        k=2**v*moved[r]+(2**(m-r)-2**r)*old[r]
        if r:k+=(2**r-1)*old[r-1]
        best=max(best,k)
        a[r]=best
    return tuple(a)
from itertools import combinations_with_replacement,product
from collections import Counter
def gr(L):
 basis={}
 for x in L:
  while x:
   j=x.bit_length()-1
   if j in basis:x^=basis[j]
   else:basis[j]=x;break
 return len(basis)
@cache
def lowwp(s):
 D=Counter()
 for d,terms in [(0,()),(1,((0,0),)),(2,((0,1),)),(2,((0,0),(0,1),(1,1))),(3,((0,1),(2,2)))]:
  for ce1,ce2 in ((0,0),(1,0),(0,1),(1,1),(1,2)):
   k=gr([ce1,ce2]);f=d+k
   if f>s:continue
   qidx={a:i for i,a in enumerate(combinations_with_replacement(range(f+2),2))}
   cidx={a:i for i,a in enumerate(combinations_with_replacement(range(f+2),3))}
   u,v=1<<f,1<<(f+1)
   def prod2(a,b):
    z=0
    for i in range(f+2):
     for j in range(f+2):
      if (a>>i)&(b>>j)&1:z^=1<<qidx[tuple(sorted((i,j)))]
    return z
   def prod3(a,b):
    z=0
    for i in range(f+2):
     if a>>i&1:
      for (j,k),h in qidx.items():
       if b>>h&1:z^=1<<cidx[tuple(sorted((i,j,k)))]
    return z
   def sq(q):
    z=0
    for (i,j),h in qidx.items():
     if i!=j and q>>h&1:z^=(1<<cidx[i,i,j])^(1<<cidx[i,j,j])
    return z
   core=sum(1<<qidx[t] for t in terms)
   norm=prod2(u,u)^prod2(u,v)^prod2(v,v)
   for a,b,w,ep in product(range(1<<d),range(1<<d),range(4),range(2)):
    q=core^(ep*norm)
    if not q:continue
    c=a^(ce1<<d);e=b^(ce2<<d)
    r=prod2(c,u)^prod2(e,v)^((w&1)*prod2(u,u))^((w>>1)*prod2(v,v))
    if not r:continue
    r1=prod2(c,v)^prod2(e,u^v)^((w&1)*prod2(v,v))^((w>>1)*prod2(u^v,u^v))
    L=[prod3(1<<i,q) for i in range(f)]+[prod3(u,r1)^prod3(v,r),prod3(u,r^r1)^prod3(v,r1)]
    sy=f+2-gr(L)
    J=[prod3(1<<i,z) for i in range(f+2) for z in (q,r,r1)]
    loss=gr(J+[sq(q)])-gr(J)
    D[s-f,sy-loss]+=1
 return D

@cache
def compressedfix(s,rem,ell,m,allow=True):
    non=False;rr=0
    if not rem:return 1
    raw=2**(rem*m+s*comb(rem,2))
    if not ell or not allow:return raw
    P=ell*(ell+1)//2
    h=s-ell-(rr if non else 0)
    gr=3*(ell//2+1)*2**(rem*m+s*comb(rem-1,2)-P)
    bad=sum(gaussian(h,r)*compressedfix(s,rem-1,max(0,ell-r-int(non)),m+(s-ell if r else s),True)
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
        if not non:
            hi=0
            AP=ell*(ell-1)//2
            def rawtail(n,v):
                return 2**(n*v+s*comb(n,2))
            for pr in range(2,ell//2+1):
                per=suffix
                for J in range(2,min(pr-1,rem)+1):
                    ALT=sum(1 if r0==0 else alt_orbit(ell,2*r0) for r0 in range(J+1))
                    chosen=gaussian(m-1,J-1)*rawtail(rem-J,m-J)
                    for fail in range(2,J+1):
                        chosen+=gaussian(m-1,fail-2)*(2**(m-AP)*ALT*rawtail(rem-fail,m-fail+1)+2**(m-P)*rawtail(rem-fail,m-fail+1+s-ell))
                    per=min(per,chosen)
                hi+=3*per
            high=2**(m-P)*hi
        paired=pqtotal(ell)*2**(2*(m-P))*2**(j*m+s*comb(j,2))
        sharp=pqtotal(ell)*2**(2*(m-P))*2**(j*(m-1)+s*comb(j,2))
        rare=2**(2*ell+2*(m-P))*2**(j*m+s*comb(j,2))
        dep=3*(ell//2-1)*2**(m-P)*dependent*2**(j*(m+s-ell-1)+s*comb(j,2))
        high=min(high,paired+dep)
        if not non:high=min(high,sharp+3*(ell//2-1)*rare+dep)
        lowq=0
        for support,loss in ((1,0),(2,0),(2,1),(3,1)):
            rad=max(0,ell-support)
            qtail=sum(gaussian(h,r)*compressedfix(s,rem-1,max(0,rad-r-int(non)),m-max(loss,bool(r)),True)
                      for r in range(min(rad,h)+1))
            one=2**(m-P-rad*h)*qtail
            if loss:
                one=min(one,paired+2**(m-P)*dependent*2**(j*(m+s-ell-1)+s*comb(j,2)))
            if loss and not non:one=min(one,sharp+rare+2**(m-P)*dependent*2**(j*(m+s-ell-1)+s*comb(j,2)))
            lowq+=one
        raw=min(raw,high+lowq+2**(m-P-ell*h)*bad)
    return min(raw,gr+2**(m-P-ell*h)*bad)

@cache
def purestack(s,rem,ell,m,allow=True):
    non=rr=0;fresh=False
    if not rem:return 1
    raw=2**(rem*m+s*comb(rem,2))
    if not ell or not allow:return raw
    P=ell*(ell+1)//2
    h=s-ell-(rr if non else 0)
    gr=3*(ell//2+1)*2**(rem*m+s*comb(rem-1,2)-P)
    bad=sum(gaussian(h,r)*purestack(s,rem-1,max(0,ell-r-int(non)),m+(s-ell if r else s),True)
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
        if not non:
            hi=0
            AP=ell*(ell-1)//2
            def rawtail(n,v):
                return 2**(n*v+s*comb(n,2))
            for pr in range(2,ell//2+1):
                per=suffix
                for J in range(2,min(pr-1,rem)+1):
                    ALT=sum(1 if r0==0 else alt_orbit(ell,2*r0) for r0 in range(J+1))
                    chosen=gaussian(m-1,J-1)*rawtail(rem-J,m-J)
                    for fail in range(2,J+1):
                        chosen+=gaussian(m-1,fail-2)*(2**(m-AP)*ALT*rawtail(rem-fail,m-fail+1)+2**(m-P)*rawtail(rem-fail,m-fail+1+s-ell))
                    per=min(per,chosen)
                hi+=3*per
            high=2**(m-P)*hi
        paired=pqtotal(ell)*2**(2*(m-P))*2**(j*m+s*comb(j,2))
        sharp=pqtotal(ell)*2**(2*(m-P))*2**(j*(m-1)+s*comb(j,2))
        rare=2**(2*ell+2*(m-P))*2**(j*m+s*comb(j,2))
        dep=3*(ell//2-1)*2**(m-P)*dependent*2**(j*(m+s-ell-1)+s*comb(j,2))
        high=min(high,paired+dep)
        if not non:high=min(high,sharp+3*(ell//2-1)*rare+dep)
        if h==0 and m==P and s in (13,14,15,16,17):
            def fr(j,m):return 2**(j*m+s*comb(j,2))
            dep2=0
            for r2 in range(min(h,ell)+1):
                qcross=gaussian(h,r2)*prod(2**ell-2**k2 for k2 in range(r2))
                syz=0 if fresh and r2 else h
                dep2+=qcross*fr(j,m-1+syz-int(r2>=2))
            dep2*=2**(m-P-ell*h)
            def pbranch(pr,num,rareval):
                ans=0
                for (pa,pb,pc,zz),amt in pencilz(ell).items():
                    if pa!=pr:continue
                    mm=m-2 if min(pb,pc)>4 else m-1
                    remE=max(0,zz-2-2*h)
                    val=compressedfix(s,j,remE,mm)
                    if min(pa,pb,pc)>6 and j:
                        low6=sum(1 if ii==0 else alt_orbit(ell,2*ii) for ii in range(4))
                        third=2**(m-2)*fr(j-1,m-3)+2**(m-ell*(ell-1)//2)*low6*fr(j-1,m-2)+2**(m-P)*fr(j-1,m-2+h)
                        val=min(val,third)
                    ans+=amt*val
                depcost=num*2**(m-P)*dep2
                old=2**(2*ell+2*(m-P))*ans+num*rareval*2**(2*(m-P))*fr(j,m)+depcost
                allpair=0; hyp=0
                for (pa,pb,pc,zz),amt in pencilz(ell).items():
                    if pa!=pr:continue
                    remE=max(0,zz-2-2*h)
                    co=compressedfix(s,j,remE,m-2)
                    for J in range(3,min(min(pa,pb,pc)//2-1,rem)+1):
                        ALT=sum(1 if jj==0 else alt_orbit(ell,2*jj) for jj in range(J+1))
                        rj=gaussian(m-2,J-2)*fr(rem-J,m-J)
                        for F0 in range(3,J+1):
                            rj+=gaussian(m-2,F0-3)*(2**(m-ell*(ell-1)//2)*ALT*fr(rem-F0,m-F0+1)+2**(m-P)*fr(rem-F0,m-F0+1+h))
                        co=min(co,rj)
                    allpair+=pencilq(ell)[pa,pb,pc,zz]*co
                    hyp+=amt*(int(pb==2)+int(pc==2))*compressedfix(s,j,remE,m-1)
                own=9 if pr==4 else (rareval if pr==2 else 0)
                cmp=m-P
                hypcap=2**(cmp+min(cmp,2*h)) if pr>=4 else 2**(2*cmp)
                sqcap=2**(cmp+h+cmp-ell*h)
                exc=2**(cmp+min(cmp,2*h))
                refined=2**(2*cmp)*allpair+exc*(72*fr(j,m-1)+own*fr(j,m))+hypcap*3*2**ell*hyp+sqcap*18*num*fr(j,m-1)+depcost
                return min(old,refined)
            high=min(high,sum(pbranch(pr,3,31 if pr==4 else 0) for pr in range(4,ell+1,2)))
        lowq=0
        for support,loss in ((1,0),(2,0),(2,1),(3,1)):
            rad=max(0,ell-support)
            qtail=sum(gaussian(h,r)*purestack(s,rem-1,max(0,rad-r-int(non)),m-max(loss,bool(r)),True)
                      for r in range(min(rad,h)+1))
            one=2**(m-P-rad*h)*qtail
            if loss:
                one=min(one,paired+2**(m-P)*dependent*2**(j*(m+s-ell-1)+s*comb(j,2)))
            if loss and not non:one=min(one,sharp+rare+2**(m-P)*dependent*2**(j*(m+s-ell-1)+s*comb(j,2)))
            if loss and h==0 and m==P and s in (13,14,15,16,17):one=min(one,pbranch(2,1,3 if support==2 else 6))
            lowq+=one
        raw=min(raw,high+lowq+2**(m-P-ell*h)*bad)
    return min(raw,gr+2**(m-P-ell*h)*bad)

@cache
def pureweighted(s,rem,ell,m,u,allow=True):
    non=rr=0;fresh=False
    def fr(j,m):return 2**(j*m+s*comb(j,2)+u*(m+s*j))
    if not rem:return fr(0,m)
    raw=fr(rem,m)
    if not ell or not allow:return raw
    P=ell*(ell+1)//2
    h=s-ell-(rr if non else 0)
    gr=3*(ell//2+1)*2**(m-P)*fr(rem-1,m)
    bad=sum(gaussian(h,r)*pureweighted(s,rem-1,max(0,ell-r-int(non)),m+(s-ell if r else s),u,True)
             for r in range(min(h,ell)+1))
    if ell>=4 and rem>=2:
        j=rem-2
        lowalt=sum(1 if r==0 else alt_orbit(ell,2*r) for r in range(3))
        choices=2**(m-1)
        exceptional=min(choices,2**max(0,m-ell*(ell-1)//2)*lowalt)
        dependent=2**(m-P)
        suffix=choices*fr(j,m-2)
        suffix+=exceptional*fr(j,m)
        suffix+=dependent*fr(j,m+s-ell-1)
        high=3*(ell//2-1)*2**(m-P)*suffix
        if not non:
            hi=0
            AP=ell*(ell-1)//2
            def rawtail(n,v):
                return fr(n,v)
            for pr in range(2,ell//2+1):
                per=suffix
                for J in range(2,min(pr-1,rem)+1):
                    ALT=sum(1 if r0==0 else alt_orbit(ell,2*r0) for r0 in range(J+1))
                    chosen=gaussian(m-1,J-1)*rawtail(rem-J,m-J)
                    for fail in range(2,J+1):
                        chosen+=gaussian(m-1,fail-2)*(2**(m-AP)*ALT*rawtail(rem-fail,m-fail+1)+2**(m-P)*rawtail(rem-fail,m-fail+1+s-ell))
                    per=min(per,chosen)
                hi+=3*per
            high=2**(m-P)*hi
        paired=pqtotal(ell)*2**(2*(m-P))*fr(j,m)
        sharp=pqtotal(ell)*2**(2*(m-P))*fr(j,m-1)
        rare=2**(2*ell+2*(m-P))*fr(j,m)
        dep=3*(ell//2-1)*2**(m-P)*dependent*fr(j,m+s-ell-1)
        high=min(high,paired+dep)
        if not non:high=min(high,sharp+3*(ell//2-1)*rare+dep)
        if h==0 and m==P and s in (13,14,15,16,17):
            dep2=0
            for r2 in range(min(h,ell)+1):
                qcross=gaussian(h,r2)*prod(2**ell-2**k2 for k2 in range(r2))
                syz=0 if fresh and r2 else h
                dep2+=qcross*fr(j,m-1+syz-int(r2>=2))
            dep2*=2**(m-P-ell*h)
            def pbranch(pr,num,rareval):
                ans=0
                for (pa,pb,pc,zz),amt in pencilz(ell).items():
                    if pa!=pr:continue
                    mm=m-2 if min(pb,pc)>4 else m-1
                    remE=max(0,zz-2-2*h)
                    val=pureweighted(s,j,remE,mm,u)
                    if min(pa,pb,pc)>6 and j:
                        low6=sum(1 if ii==0 else alt_orbit(ell,2*ii) for ii in range(4))
                        third=2**(m-2)*fr(j-1,m-3)+2**(m-ell*(ell-1)//2)*low6*fr(j-1,m-2)+2**(m-P)*fr(j-1,m-2+h)
                        val=min(val,third)
                    ans+=amt*val
                depcost=num*2**(m-P)*dep2
                old=2**(2*ell+2*(m-P))*ans+num*rareval*2**(2*(m-P))*fr(j,m)+depcost
                allpair=0; hyp=0
                for (pa,pb,pc,zz),amt in pencilz(ell).items():
                    if pa!=pr:continue
                    remE=max(0,zz-2-2*h)
                    co=pureweighted(s,j,remE,m-2,u)
                    for J in range(3,min(min(pa,pb,pc)//2-1,rem)+1):
                        ALT=sum(1 if jj==0 else alt_orbit(ell,2*jj) for jj in range(J+1))
                        rj=gaussian(m-2,J-2)*fr(rem-J,m-J)
                        for F0 in range(3,J+1):
                            rj+=gaussian(m-2,F0-3)*(2**(m-ell*(ell-1)//2)*ALT*fr(rem-F0,m-F0+1)+2**(m-P)*fr(rem-F0,m-F0+1+h))
                        co=min(co,rj)
                    allpair+=pencilq(ell)[pa,pb,pc,zz]*co
                    hyp+=amt*(int(pb==2)+int(pc==2))*pureweighted(s,j,remE,m-1,u)
                own=9 if pr==4 else (rareval if pr==2 else 0)
                cmp=m-P
                hypcap=2**(cmp+min(cmp,2*h)) if pr>=4 else 2**(2*cmp)
                sqcap=2**(cmp+h+cmp-ell*h)
                exc=2**(cmp+min(cmp,2*h))
                refined=2**(2*cmp)*allpair+exc*(72*fr(j,m-1)+own*fr(j,m))+hypcap*3*2**ell*hyp+sqcap*18*num*fr(j,m-1)+depcost
                return min(old,refined)
            high=min(high,sum(pbranch(pr,3,31 if pr==4 else 0) for pr in range(4,ell+1,2)))
        lowq=0
        for support,loss in ((1,0),(2,0),(2,1),(3,1)):
            rad=max(0,ell-support)
            qtail=sum(gaussian(h,r)*pureweighted(s,rem-1,max(0,rad-r-int(non)),m-max(loss,bool(r)),u,True)
                      for r in range(min(rad,h)+1))
            one=2**(m-P-rad*h)*qtail
            if loss:
                one=min(one,paired+2**(m-P)*dependent*fr(j,m+s-ell-1))
            if loss and not non:one=min(one,sharp+rare+2**(m-P)*dependent*fr(j,m+s-ell-1))
            if loss and h==0 and m==P and s in (13,14,15,16,17):one=min(one,pbranch(2,1,3 if support==2 else 6))
            lowq+=one
        raw=min(raw,high+lowq+2**(m-P-ell*h)*bad)
    return min(raw,gr+2**(m-P-ell*h)*bad)


@cache
def onecore(s,x):
    P=s*(s+1)//2
    w=lambda u:pureweighted(s,x-u,s,P,u) if x>=u else 0
    # 12 imprimitive degree-32, 4 degree-64; primitive/E4 degree-16 rows
    # excluded in t=1 as the quotient moving part alone has rank four.
    # C4² rows counts by fixed quotient dimension are 3,9,3.
    # E4 rows counts (at z=1,2) are 3,1.
    C=sum(w(u) for u in range(3))
    E=sum(gaussian(4,u)*w(u) for u in range(5))
    return C*(3+9*2**s+3*2**(2*s))+E*(3*2**s+2**(2*s))
@cache
def partitions(n,k=1):
    if n==0:return 1
    return sum(partitions(n-j,j) for j in range(k,n+1))
@cache
def centerweighted(s,x,u):
    P=s*(s+1)//2
    C=purestack(s,x,s,P)
    if not u:return C
    return sum(2**(u*z)*min(C,partitions(z)*purestack(s,x-z,s,P)*2**(z*(P+s*(x-z)))) for z in range(u,x+1))
@cache
def wide_raw(s,t,n,j,m,v):
    if not j:return 2**(n*m+s*comb(n,2))
    a=2**(2*v)*wide_raw(s,t,n,j-1,m+2*t+1,v+s+t)
    if n:a+=2**m*wide_raw(s,t,n-1,j,m+s,v+t)
    return a
@cache
def wide_mixed(s,t,n,j,ell,m,v):
    if not j:return compressedfix(s,n,ell,m)
    raw=wide_raw(s,t,n,j,m,v)
    if not ell:return raw
    h=s-ell;P=ell*(ell+1)//2
    def fixed(rad,mm,vv):
        return 2**(m-P-rad*h)*sum(gaussian(h,r)*wide_mixed(s,t,n-1,j,rad-r,mm,vv)
            for r in range(min(rad,h)+1))
    R=2**(2*(v-t*ell))*sum(gaussian(2*t,r)*wide_mixed(s,t,n,j-1,ell-r,m+2*t+1,v+s+t)
        for r in range(min(2*t,ell)+1))
    if n:
        R+=fixed(ell,m+s,v+t) # pure zero (including zero itself as an upper)
        R+=fixed(ell-1,m,v)  # nonzero pure rank-zero square
        for rank in range(2,ell+1,2):
            R+=fixed(ell-rank,m-int(rank>=4),v) # split, no radical square
            R+=fixed(ell-rank,m-1,v) # nonsplit
            if rank<ell:R+=fixed(ell-rank-1,m-1,v) # radical square
    return min(raw,R)
@cache
def wide_first_fixed(s,t,x,y):
    assert x and y
    m=s*(s+1)//2+t*t;v=s*t+t*(t+1)//2
    norm=3*(s//2+1)*(t+1)
    if x>=2:
        pair=pqtotal(s)*2**(2*t*t)*wide_raw(s,t,x-2,y,m,v)
        pair+=16*wide_raw(s,t,x-2,y,m+1,v)
        pair+=norm*2**(m-1)*wide_raw(s,t,x-2,y,m,v)
    else:
        pair=0
    hi=3*max(0,s//2-1)*(t+1); lo=4*(t+1)
    sing=(2**s-1)*(4**t-1)
    fw=2**(2*v)*(hi*wide_raw(s,t,x-1,y-1,m-1,v+1)
                    +lo*wide_mixed(s,t,x-1,y-1,max(0,s-3-2*t),m,v+1)
                    +t*wide_mixed(s,t,x-1,y-1,max(0,s-2*t),m+3,v+1))
    fw+=sing*(hi*wide_raw(s,t,x-1,y-1,m,v+1)
                 +lo*wide_mixed(s,t,x-1,y-1,max(0,s-3-2*t),m+1,v+1))
    return pair+fw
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
                if not non and t+y==2 and 12<=s and s+4<=27:continue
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
                    if x and (not non or rr<=s//2) and ((t==1 and y==1) or y==0) and x+y>=2:
                        f=s-2*rr
                        m0=s*(s+1)//2+t*t
                        m1=s*t+t*(t+1)//2
                        @cache
                        def suffix(n,y,m,v):
                            if non and rr:
                                R=max(0,rr*(s-rr)-(x-n))
                                vals=taumix(n,y,m,v,s)
                                return vals[R]*2**sum(max(0,R-i) for i in range(n)) if R<len(vals) else 0
                            if n==0:return 2**(D*v*y)
                            if not y:return 2**(n*m+s*comb(n,2))
                            return 2**m*suffix(n-1,y,m+s,v+1)+2**(D*v)*suffix(n,0,m+3,v)
                        @cache
                        def mixed(n,y,ell,m,v):
                            if not non and not y:return compressedfix(s,n,ell,m)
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
                        pencil_base=0
                        pencil_low=0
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
                                        bound+=2**(m0-1)*suffix(n-1,0,m,m1)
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
                            fac=(2 if j==0 else 3)*H
                            costs+=fac*prob
                            if j<2:pencil_low+=fac*prob
                            pencil_base+=fac*(prob if j<2 else min(mixed(n,y,max(0,f-rr-2*j-1-int(non)),m0,m1),y*(reg*afterW(False)+sing*afterW(True))) if y else (prob if j<2 else 0))
                        if not non and t==1 and s>=3:
                            generic0=2*H*mixed(n,y,max(0,s-1),m0,m1)
                            generic1=3*H*mixed(n,y,max(0,s-3),m0,m1)
                            exact0=mixed(n,y,s,m0-1,m1)+mixed(n,y,s-1,m0,m1)+mixed(n,y,s-1,m0-1,m1)
                            exact1=mixed(n,y,s-2,m0,m1)+3*mixed(n,y,s-2,m0-1,m1)+2*mixed(n,y,s-3,m0-1,m1)
                            adjustment=(generic0-min(generic0,exact0))+(generic1-min(generic1,exact1))
                            costs-=adjustment
                            pencil_base-=adjustment
                            pencil_low-=adjustment
                        if n:
                            pencil=pqtotal(f)*2**(2*(m0-f*(f+1)//2))*suffix(n-1,y,m0,m1)
                            costs=min(costs,pencil_base+pencil)
                            if y and not non:
                                PW=pqtotal(s)*2**2*(2**(2*m1)*suffix(n-1,0,m0+1,m1)+3*(2**s-1)*suffix(n-1,0,m0,m1))
                                if n:
                                    K=pqtotal(s)*2**2
                                    rows=pencilr(s)
                                    LB=sum(w for (a,b,c),w in rows.items() if a>=4 and min(b,c)<=4)
                                    HG=sum(w for (a,b,c),w in rows.items() if a>=4 and min(b,c)>4)
                                    mm=lambda m: suffix(n-1,0,m,m1)
                                    singL=3*(2**s-1)
                                    allL=2**(2*m1)
                                    goodp=HG*2**(2*s+2)*(allL*mm(m0-2)+singL*mm(m0-1)) if HG else 0
                                    badp=LB*2**(2*s+2)*(allL*mm(m0-1)+singL*mm(m0)) if LB else 0
                                    rare=210*6*2*(allL+singL)*mm(m0+1)
                                    dep=6*(s//2+1)*2*(allL+singL)*mm(m0+1)
                                    np=K*singL*mm(m0)
                                    PW=min(PW,goodp+badp+rare+dep+np)
                                costs=min(costs,pencil_low+pencil+PW)
                                if t==1 and s>=3:
                                    def lm(ell,mm):
                                        return 2**(2*(m1-ell))*sum(gaussian(2,r)*mixed(n,0,ell-r,mm,m1) for r in range(min(2,ell)+1))
                                    lowW=lm(s,m0+2)+2*lm(s-1,m0+1)+2*lm(s-2,m0+1)+2*lm(s-2,m0)+2*lm(s-3,m0)
                                    K=pqtotal(s)*2**2
                                    common=16*mixed(n-1,1,max(0,s-3),m0+1,m1)
                                    lowFixAll=K*suffix(n-1,1,m0,m1)+common
                                    if n>=2:
                                        nextfixed=K*2**m0*(suffix(n-2,1,m0,m1)+suffix(n-2,1,m0+3,m1+1))
                                        nextmoving=K*(2**(2*m1)*suffix(n-1,0,m0,m1)+3*(2**s-1)*suffix(n-1,0,m0+1,m1))
                                        PP=pencilr(s)
                                        highall=sum(w for r,w in PP.items() if min(r)>4)
                                        mixedhi=sum(w for r,w in PP.items() if min(r)<=4 and max(r)>=6)
                                        allsmall=kpair(s)-highall-mixedhi
                                        Wreg=2**(2*m1)
                                        Wsing=3*(2**s-1)
                                        Qst=lambda p,m:p*2**(2*s+2)*(Wreg*suffix(n-1,0,m,m1)+Wsing*suffix(n-1,0,m+1,m1))
                                        ranktotal=0
                                        for (pa,pb,pc,z),multiplicity in pencilz(s).items():
                                            mm=m0-2 if min(pa,pb,pc)>4 else m0-1 if max(pa,pb,pc)>=6 else m0
                                            ell=max(0,z-4)
                                            ranktotal+=multiplicity*2**(2*s+2)*(Wreg*compressedfix(s,n-1,ell,mm)+Wsing*compressedfix(s,n-1,ell,mm+1))
                                        nextmoving=min(nextmoving,ranktotal)
                                        nextmoving+=64*mixed(n-1,1,max(0,s-3),m0,m1)
                                        nextmoving+=12*3*(s//2+1)*2**(2*m1)*suffix(n-1,0,m0+1,m1)
                                        lowFixAll=min(lowFixAll,nextfixed+nextmoving+common)
                                    noninf=suffix(n-1,1,m0,m1)
                                    if n>=2:
                                        nf=2**m0*suffix(n-2,1,m0+1,m1)
                                        nm=2**(2*m1)*suffix(n-1,0,m0,m1)+3*(2**s-1)*suffix(n-1,0,m0+1,m1)
                                        noninf=min(noninf,nf+nm)
                                    noncap=pqtotal(s)*2**3*noninf
                                    stack=0
                                    for used in range(2,x+1):
                                        pref=min(pqtotal(s)*2**3,5*2**m0) if used==2 else 5*2**m0
                                        remain=x-used
                                        exitw=2**(2*m1)*suffix(remain,0,m0,m1)+3*(2**s-1)*suffix(remain,0,m0+1,m1)
                                        exitf=2**(m0-1)*suffix(remain-1,1,m0+1,m1) if remain else 0
                                        stack+=pref*(exitw+exitf)
                                    if n>=2:
                                        D4=sum(1 if i==0 else alt_orbit(s,2*i) for i in range(3))
                                        goodfix=2**(m0-1)*suffix(n-2,1,m0-1,m1)+2**(m0-s*(s-1)//2)*D4*suffix(n-2,1,m0+1,m1)
                                        goodmove=2**(2*m1)*suffix(n-1,0,m0-1,m1)+3*(2**s-1)*suffix(n-1,0,m0,m1)
                                        noncap=min(noncap,pqtotal(s)*2**3*(goodfix+goodmove)+1024*noninf)
                                    lowFixAll+=min(noncap,stack)
                                    costs=min(costs,lowW+lowFixAll+PW)
                        if not non and not y and n:
                            K=pqtotal(s)*2**(2*t*t)
                            pairs=K*suffix(n-1,0,m0,m1)+16*suffix(n-1,0,m0+1,m1)
                            noninfl=2*K*suffix(n-1,0,m0,m1)
                            if n>=2:
                                rrfix=K*2**m0*(suffix(n-2,0,m0,m1)+suffix(n-2,0,m0+3,m1+1))
                                pairs=min(pairs,rrfix+16*suffix(n-1,0,m0+1,m1))
                                noninfl=min(noninfl,2*K*2**m0*suffix(n-2,0,m0+1,m1))
                            costs=min(costs,pairs+noninfl)
                        if not non and not y:
                            D0=0
                            for u0 in range(min(t*t,x)+1):
                                for c0 in range(u0+1):
                                    if x-c0<u0-c0:continue
                                    # Literal glue map on remaining central coordinates.
                                    D0+=gaussian(t*t,u0)*gaussian(u0,c0)*centerweighted(s,x-c0,u0-c0)
                            costs=min(costs,D0)
                        U=min(U,costs)
                    Fupper=U
                    if y:
                        moving=E+B*x-2*t*x-D*(s+t)*(y-1)
                        singular=(2**s-1)*((2**t-1) if non else (4**t-1))
                        first=2**A
                        sing=singular
                        if t==1:
                            first=min(first,(12 if rr==1 else 1340) if non and rr else (20 if non else 7))
                            sing=min(sing,(3 if rr==1 else 30) if non and rr else (3 if non else 1))
                        elif not non:
                            first=min(first,2**(t*(t+1))*sum(gaussian(2*t,r) for r in range(2*t+1)))
                            sing=min(sing,4**t-1)
                        R=first*2**(moving-x-A)
                        S=sing*2**(moving-A)
                        W=R+S
                        if x and y==1 and (t==1 or not non):
                            u=max(0,s-2*rr-(1 if non else 2*t))
                            v=max(0,s-2*rr-1)
                            C=3*(u//2+1)
                            D0=3*(v//2+1)
                            V=first*C*2**(moving-x-A-u*(u+1)//2)+sing*D0*2**(moving-A-v*(v+1)//2)
                            @cache
                            def tail(rem,ell,m,allow,fresh=False):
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
                                    if not non:
                                        hi=0
                                        AP=ell*(ell-1)//2
                                        def rawtail(n,v):
                                            return 2**(n*v+s*comb(n,2))
                                        for pr in range(2,ell//2+1):
                                            per=suffix
                                            for J in range(2,min(pr-1,rem)+1):
                                                ALT=sum(1 if r0==0 else alt_orbit(ell,2*r0) for r0 in range(J+1))
                                                chosen=gaussian(m-1,J-1)*rawtail(rem-J,m-J)
                                                for fail in range(2,J+1):
                                                    chosen+=gaussian(m-1,fail-2)*(2**(m-AP)*ALT*rawtail(rem-fail,m-fail+1)+2**(m-P)*rawtail(rem-fail,m-fail+1+s-ell))
                                                per=min(per,chosen)
                                            hi+=3*per
                                        high=2**(m-P)*hi
                                    paired=pqtotal(ell)*2**(2*(m-P))*2**(j*m+s*comb(j,2))
                                    sharp=pqtotal(ell)*2**(2*(m-P))*2**(j*(m-1)+s*comb(j,2))
                                    rare=2**(2*ell+2*(m-P))*2**(j*m+s*comb(j,2))
                                    dep=3*(ell//2-1)*2**(m-P)*dependent*2**(j*(m+s-ell-1)+s*comb(j,2))
                                    high=min(high,paired+dep)
                                    if not non:high=min(high,sharp+3*(ell//2-1)*rare+dep)
                                    if not non and t==1 and y==1 and s in (14,15,16):
                                        def fr(j,m):return 2**(j*m+s*comb(j,2))
                                        dep2=0
                                        for r2 in range(min(h,ell)+1):
                                            qcross=gaussian(h,r2)*prod(2**ell-2**k2 for k2 in range(r2))
                                            syz=0 if fresh and r2 else h
                                            dep2+=qcross*fr(j,m-1+syz-int(r2>=2))
                                        dep2*=2**(m-P-ell*h)
                                        def pbranch(pr,num,rareval):
                                            ans=0
                                            for (pa,pb,pc,zz),amt in pencilz(ell).items():
                                                if pa!=pr:continue
                                                mm=m-2 if min(pb,pc)>4 else m-1
                                                remE=max(0,zz-2-2*h)
                                                val=compressedfix(s,j,remE,mm)
                                                if min(pa,pb,pc)>6 and j:
                                                    low6=sum(1 if ii==0 else alt_orbit(ell,2*ii) for ii in range(4))
                                                    third=2**(m-2)*fr(j-1,m-3)+2**(m-ell*(ell-1)//2)*low6*fr(j-1,m-2)+2**(m-P)*fr(j-1,m-2+h)
                                                    val=min(val,third)
                                                ans+=amt*val
                                            depcost=num*2**(m-P)*dep2
                                            old=2**(2*ell+2*(m-P))*ans+num*rareval*2**(2*(m-P))*fr(j,m)+depcost
                                            allpair=0; hyp=0
                                            for (pa,pb,pc,zz),amt in pencilz(ell).items():
                                                if pa!=pr:continue
                                                remE=max(0,zz-2-2*h)
                                                co=compressedfix(s,j,remE,m-2)
                                                for J in range(3,min(min(pa,pb,pc)//2-1,rem)+1):
                                                    ALT=sum(1 if jj==0 else alt_orbit(ell,2*jj) for jj in range(J+1))
                                                    rj=gaussian(m-2,J-2)*fr(rem-J,m-J)
                                                    for F0 in range(3,J+1):
                                                        rj+=gaussian(m-2,F0-3)*(2**(m-ell*(ell-1)//2)*ALT*fr(rem-F0,m-F0+1)+2**(m-P)*fr(rem-F0,m-F0+1+h))
                                                    co=min(co,rj)
                                                allpair+=pencilq(ell)[pa,pb,pc,zz]*co
                                                hyp+=amt*(int(pb==2)+int(pc==2))*compressedfix(s,j,remE,m-1)
                                            own=9 if pr==4 else (rareval if pr==2 else 0)
                                            cmp=m-P
                                            hypcap=2**(cmp+min(cmp,2*h)) if pr>=4 else 2**(2*cmp)
                                            sqcap=2**(cmp+h+cmp-ell*h)
                                            exc=2**(cmp+min(cmp,2*h))
                                            refined=2**(2*cmp)*allpair+exc*(72*fr(j,m-1)+own*fr(j,m))+hypcap*3*2**ell*hyp+sqcap*18*num*fr(j,m-1)+depcost
                                            return min(old,refined)
                                        high=min(high,sum(pbranch(pr,3,31 if pr==4 else 0) for pr in range(4,ell+1,2)))
                                    lowq=0
                                    for support,loss in ((1,0),(2,0),(2,1),(3,1)):
                                        rad=max(0,ell-support)
                                        qtail=sum(gaussian(h,r)*tail(rem-1,max(0,rad-r-int(non)),m-max(loss,bool(r)),True)
                                                  for r in range(min(rad,h)+1))
                                        one=2**(m-P-rad*h)*qtail
                                        if loss:
                                            one=min(one,paired+2**(m-P)*dependent*2**(j*(m+s-ell-1)+s*comb(j,2)))
                                        if loss and not non:one=min(one,sharp+rare+2**(m-P)*dependent*2**(j*(m+s-ell-1)+s*comb(j,2)))
                                        if loss and not non and t==1 and y==1 and s in (14,15,16):one=min(one,pbranch(2,1,3 if support==2 else 6))
                                        lowq+=one
                                    raw=min(raw,high+lowq+2**(m-P-ell*h)*bad)
                                return min(raw,gr+2**(m-P-ell*h)*bad)
                            m0=s*(s+1)//2+t*t
                            V=min(V,first*tail(x,u,m0,True,True)+sing*tail(x,v,m0+1,True,True))
                            if not non and t==1:
                                V=min(V,tail(x,s,m0,True,True)+3*tail(x,max(0,s-1),m0,True,True)+2*tail(x,max(0,s-2),m0,True,True)+tail(x,max(0,s-1),m0+1,True,True))
                            if non and rr:
                                startR=rr*(s-rr)
                                baseLoss=sum(max(0,startR-i) for i in range(x))
                                def Raw(j,m,R):
                                    return tauraw(j,m,R,s)
                                @cache
                                def tail2(rem,ell,m,R):
                                    raw=Raw(rem,m,R)
                                    if not rem or not ell:return raw
                                    P=ell*(ell+1)//2
                                    h=s-ell-rr
                                    zero=2**(m-P-ell*h-R)*sum(gaussian(h,r)*tail2(rem-1,max(0,ell-r-1),m+(s-ell if r else s),max(0,R-1))
                                               for r in range(min(ell,h)+1))
                                    many=3*(ell//2+1)*2**(m-P-R)*Raw(rem-1,m,R)
                                    if ell>=4 and rem>=2:
                                        j=rem-2
                                        alt=sum(1 if r==0 else alt_orbit(ell,2*r) for r in range(3))
                                        paired=kpair(ell)*2**(2*ell+2*(m-P-R))*Raw(j,m,R)
                                        dep=2**(2*(m-P-R))*Raw(j,m+s-ell-1,max(0,R-1))
                                        sep=2**(m-1-R)*Raw(j,m-2,R)+2**(m-ell*(ell-1)//2-R)*alt*Raw(j,m,R)
                                        high=min(3*(ell//2-1)*2**(m-P-R)*sep,paired)+3*(ell//2-1)*dep
                                        for support,loss in ((1,0),(2,0),(2,1),(3,1)):
                                            rad=ell-support
                                            a1=2**(m-P-rad*h-R)*sum(gaussian(h,r)*tail2(rem-1,max(0,rad-r-1),m-max(loss,bool(r)),R)
                                                       for r in range(min(rad,h)+1))
                                            if loss:a1=min(a1,paired+dep)
                                            high+=a1
                                        many=min(many,high)
                                    return min(raw,zero+many)
                                V=min(V,2**baseLoss*(first*tail2(x,u,m0,startR)+sing*tail2(x,v,m0+1,startR)))
                            W=min(W,V)
                        allfirst=min(2**A,16) if non and rr==1 and t==1 else first
                        movingupper=gaussian(x+y-1,x,2**B)*min(allfirst*2**(moving-A),W)
                        if not non and t==1 and y==2:
                            m0=s*(s+1)//2+1; v0=s+1
                            @cache
                            def rawmix(n,y,m,v):
                                if not y:return 2**(n*m+s*comb(n,2))
                                if not n:return 2**(2*v)
                                return 2**m*rawmix(n-1,1,m+s,v+1)+2**(2*v)*rawmix(n,0,m+3,v)
                            @cache
                            def mixmove(n,y,l,m,v):
                                if not y:return compressedfix(s,n,l,m)
                                raw=rawmix(n,y,m,v)
                                if not l:return raw
                                h=s-l;P=l*(l+1)//2
                                out=0
                                if n:
                                    out+=3*(l//2+1)*2**(m-P)*rawmix(n-1,y,m,v+1)
                                    out+=2**(m-P-l*h)*sum(gaussian(h,r)*mixmove(n-1,y,l-r,m+(h if r else s),v+1) for r in range(min(l,h)+1))
                                if y:
                                    out+=2**(2*(v-l))*sum(gaussian(2,r)*mixmove(n,0,l-r,m+3,v+1) for r in range(min(2,l)+1))
                                return min(raw,out or raw)
                            altmove=mixmove(x,1,s,m0,v0)
                            if s:
                                altmove+=3*mixmove(x,1,s-1,m0,v0)+mixmove(x,1,s-1,m0+1,v0)
                            if s>=2:
                                altmove+=2*mixmove(x,1,s-2,m0,v0-1)
                            movingupper=min(movingupper,altmove)
                        U+=movingupper
                    if not non and t==1 and y==1:
                        Qbound=onecore(s,x)
                        if k==41 and s in (14,15,16):print("PRE-MASK-JOINT",s,x,Qbound.bit_length(),U.bit_length(),flush=True)
                        U=min(U,Qbound)
                    if not non and t+y==3 and y and 13<=s<=20:
                        alt=wide_mixed(s,t,x,y,s,s*(s+1)//2+t*t,s*t+t*(t+1)//2)
                        if k==41:print("WIDE",s,t,x,y,U.bit_length(),alt.bit_length(),flush=True)
                        if x:
                            fa=wide_first_fixed(s,t,x,y)
                            if k==41:print("FWDEC",s,t,Fupper.bit_length(),fa.bit_length(),movingupper.bit_length(),flush=True)
                            U=min(U,fa+movingupper)
                        U=min(U,alt)
                    if not (x+y):
                        U=1
                    if k==36 and not non and ((t==1 and y==1 and s in (14,15,16)) or (t==2 and y==0 and s in (14,15,16))):
                        print("BIN",s,t,x,y,U.bit_length(),flush=True)
                    if non:
                        Rr=rr*(s-rr)
                        loss=sum(max(0,Rr-i) for i in range(x))
                        U=(U*2**(s*x+2*t*y+c))//2**loss
                    if k==41 and not non and U.bit_length()>=5000:print("NORMAL-SURVIVING",s,t,x,y,U.bit_length(),flush=True)
                    answer+=U
                    if not non:
                        BY[y]=BY.get(y,0)+U
                        if y==1 and t==1 and s in (14,15,16) and k==36: print("ACTIVE",s,x,Fupper.bit_length(),movingupper.bit_length(),flush=True)
    return answer

BY={}
for a,lbit in ((41,5063),):
 k,l=dyadic_parameters(a+2);Y=good(k,l,0);Z=gl(k)*gl(l)
 N,S=count(a,False),0
 print(a,(Y//Z).bit_length()-1,lbit,N.bit_length(),S.bit_length(),(N+S).bit_length(),flush=True)
 print("BY-Y",[(j,k.bit_length()) for j,k in sorted(BY.items()) if k],flush=True)
 R=(BY[0]*Z*10**12)//Y
 print("Y-ZERO-RATIO",R,10**12,"QUARTILE",4*BY[0]*Z<=Y,flush=True)
 RN=(N*Z*10**12)//Y
 print('NORMAL-QUARTILE',4*N*Z<=Y)
 print("NORMAL-RATIO",RN,10**12,"QUARTILE",4*N*Z<=Y,flush=True)
 assert 4*N*Z<=Y
