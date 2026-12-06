"""Integer sparse-color and p-adic-pruned exact rainbow 2-factor sieves."""
from fractions import Fraction
from math import prod
from core import assignments,prepare,constants,coefficient,coeff_dp

D_BOUNDS={3:(306,2902),4:(235,2924),5:(191,2938),8:(122,2961),9:(109,2965),10:(99,2968),16:(62,2980),32:(32,2990)}
DEC_DEN=10000
PRIME_CAPS={3:17,4:29,5:37,8:73,10:103}
def check_base(q,j,L):
    d=DEC_DEN;a=2*j
    assert a*q<d
    assert 3**(d-j)*1000**d < L**d
    assert 3**d*d**d*(q-1)**(d-a)*1000**d < L**d*q**d*a**a*(d-a)**(d-a)
    return L
def rational_base(D):
    j,L=D_BOUNDS[D]
    return check_base(2*D+1,j,L)
def integer_half_small(R,audit=False):
    n=len(R)
    assert 2*sum(len(E)<=3 for E in R)>=n
    return integer(R,n*149//DEC_DEN,audit=audit)
def suffix_table(Q):
    n=len(Q);T=[[0]*(n+1) for _ in range(n+1)]
    T[n]=[1]*(n+1)
    for j in range(n-1,-1,-1):
        B=T[j+1]
        T[j]=[(Q[j]-1)*B[k]+(B[k-1] if k else 0) for k in range(n+1)]
    return T
def choose(P,h,domains,encode,limit):
    n=len(P);Q=[len(v) for v in domains];T=suffix_table(Q)
    shift=[];selected=[];cur=3**h*T[0][min(limit,n)];init=cur
    remaining_products=[1]*(n+1)
    for j in range(n-1,-1,-1):remaining_products[j]=Q[j]*remaining_products[j+1]
    trace=[]
    for j in range(n):
        all_base=0;delta=[0]*Q[j]
        for x,_ in assignments(h):
            Z=encode(constants(P,x))
            k=limit-sum(a==z for a,z in zip(selected,Z))
            if k<0:continue
            B=T[j+1];v0=B[min(k,n)];v1=B[min(k-1,n)] if k else 0
            i=Z[j]
            assert 0<=i<Q[j]
            all_base+=v0;delta[i]+=v1-v0
        all_scores=[all_base+d for d in delta]
        assert sum(all_scores)==cur and min(all_scores)>=0
        v=min(range(Q[j]),key=lambda v:all_scores[v]);cur=all_scores[v]
        shift.append(domains[j][v]);selected.append(v)
        trace.append((cur,remaining_products[j+1]))
    return shift,cur,(init,remaining_products[0]),trace

def integer(R,b=None,D=None,shift=None,audit=False):
    n=len(R)
    if b is None:
        if D is not None:
            assert prod(map(len,R))<=D**n
            b=n*D_BOUNDS[D][0]//DEC_DEN
        else:
            mu=sum((Fraction(1,2*len(C)+1) for C in R),Fraction())
            b=int(mu/8)
    assert 0<=b<=n
    if not n:return 1,(1,(),(1,1),())
    if any(not E for E in R):return 0,(0,(),(0,1),())
    P=prepare(R,b);s=[len(A) for A,_,_ in P]
    Q=[range(-x,x+1) for x in s]
    z=None
    if shift is None:
        shift,z,initial,trace=choose(P,n-b,Q,lambda C:[x+y for x,y in zip(C,s)],2*b)
    else:
        assert len(shift)==n and all(x in r for x,r in zip(shift,Q))
        initial=None;trace=None
    live=total=0
    for h,w in assignments(n-b):
        C=[p-a for p,a in zip(constants(P,h),shift)]
        if C.count(0)>2*b:
            if audit:assert coeff_dp(C,P,h,b)==0
            continue
        live+=1;v=coefficient(C,P,h,b)
        if audit:assert v==2**b*coeff_dp(C,P,h,b)
        total+=v*w
    if z is not None:assert z==live
    r,rem=divmod(total,2**n);assert not rem and r>=0
    return r,(live,tuple(shift),initial,trace)

def coefficient_mod(C,P,h,b,M):
    t=2*b;v=0
    for x,w in assignments(b):
        A=[1]+[0]*t
        for j,(_,L,B) in enumerate(P):
            l=sum(x[u]*h[v] for u,v in L)
            q=sum(x[u]*x[y] for u,y in B)
            for k in range(t,-1,-1):
                A[k]=(A[k]*C[j]+(A[k-1]*l if k else 0)+(A[k-2]*q if k>=2 else 0))%M
        v=(v+w*A[-1])%M
    return v

def prime(p):
    return p>=2 and all(p%d for d in range(2, int(p**.5)+1))

def padic(R,p,k,b=None,shift=None,audit=False):
    assert p%2 and prime(p) and k>=1
    n=len(R)
    if b is None:b=n//(32*p)
    z=None;mod=p**k;threshold=2*b+k-1
    P=prepare(R,b)
    if shift is None:
        shift,z,initial,trace=choose(P,n-b,[range(p)]*n,lambda C:[x%p for x in C],threshold)
    else:
        assert len(shift)==n and all(0<=x<p for x in shift)
        initial=None;trace=None
    live=v=0
    for h,w in assignments(n-b):
        C=[x-y for x,y in zip(constants(P,h),shift)]
        if sum(x%p==0 for x in C)>threshold:
            if audit:assert coeff_dp(C,P,h,b)%mod==0
            continue
        live+=1;z0=coefficient_mod(C,P,h,b,mod)
        if audit:assert z0==(1<<b)*coeff_dp(C,P,h,b)%mod
        v=(v+w*z0)%mod
    if z is not None:assert live==z
    return v*pow(pow(2,n,mod),-1,mod)%mod,(live,tuple(shift),initial,trace)

def CRT(red,upper):
    out=0;mod=1
    for a,b in red:
        out += mod*(((a-out)*pow(mod,-1,b))%b)
        mod*=b
    assert mod>upper and 0<=out<=upper
    return out

def crt_count(R,plans,audit=False):
    upper=prod(map(len,R))
    if upper==0:return 0
    assert prod(p**k for p,k,b in plans)>upper
    return CRT([(padic(R,p,k,b,audit=audit)[0],p**k) for p,k,b in plans],upper)

def log_range(x,terms=256):
    y=Fraction(x-1,x+1);t=y;S=0
    for j in range(terms):
        S+=t/(2*j+1);t*=y*y
    return 2*S,2*(S+t/((2*terms+1)*(1-y*y)))

def cert_crt_plan(D):
    P=[p for p in range(3,PRIME_CAPS[D]+1,2) if prime(p)]
    L=sum((Fraction(3,4*p)*log_range(p)[0] for p in P),Fraction())
    assert L>log_range(D)[1]
    return P
