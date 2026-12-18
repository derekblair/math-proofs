"""Weighted marked low-reserve check; no unrestricted moving-action claim."""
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
    if (b,d) in CUTOFF:
        z=CUTOFF[b,d]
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
CUTOFF={}

def marked_weight(b,d):
    return 2**(2*d)+2**d*(2**(b-d)+1)

def low_term(b,d,z):
    CUTOFF.clear()
    e=b-d
    if z is not None:
        CUTOFF[b,d]=z
    answer=core_types_remaining(b,d)
    if z is not None:
        N=d*(d+1)//2
        answer+=sum(2**(delta*N+d*comb(delta,2)+(e-delta)*(N+d*delta))
                    for delta in range(e-z))
    CUTOFF.clear()
    return answer*marked_weight(b,d)

def finite(a):
    b=a-2
    k,l=dyadic_parameters(a+2)
    Y=good(k,l,0)
    Z=gl(k)*gl(l)
    goal=(Y//Z).bit_length()-1
    total=0
    changes=[]
    for d in range(1,b+1):
        base=low_term(b,d,None)
        best=base
        marker=None
        if base.bit_length()>=goal-20:
            for z in range(b-d+1):
                new=low_term(b,d,z)
                if new<best:
                    best,marker=new,z
        total+=best
        if marker is not None:
            changes.append((d,marker))
    assert Y>=4*total*Z,(a,goal,total.bit_length())
    return goal,total.bit_length(),changes

def funded_uniform(b,d):
    e=b-d
    return (d>=5 and d*(d+1)//2-e>=6 and d*d+11*d-9*b-23>=0)

def uniform_bound_finite(a):
    b=a-2
    m=a+2
    k,l=dyadic_parameters(m)
    # Both lost fractions in good(k,l,0) are at most 1/4.
    assert 2*m-1-k*l<=-2 and l-k*(k+1)//2<=-2
    E=k*(k+1)*l//2-k*k-l*l
    R=[(d*b*(b-d))//2+max(2*d,b)+2
       for d in range(1,b+1) if not funded_uniform(b,d)]
    log2_ranks=(len(R)-1).bit_length() if len(R)>=2 else 0
    upper=max(R,default=0)+log2_ranks
    assert E-3>=upper,(a,E-3,upper)
    return E-1,upper,len(R)

if __name__=='__main__':
    for a in range(33,207):
        print('DIRECT',a,*finite(a),flush=True)
    for a in range(207,326):
        print('INTEGER-UNIFORM',a,*uniform_bound_finite(a))
    print('TAIL, a>=326: see proof.md for the polynomial implication')
