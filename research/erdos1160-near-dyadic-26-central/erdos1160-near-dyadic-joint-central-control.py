"""Exact joint partial bridge between the full small rows and a>=80 tails."""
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
    K=(2 if d==k else 1)*gl(4)*gauss4(b+4-d)*alpha(d,c,kind)*(2**(b-d+1)+3 if EXTRA else 1)
    return good(d,4,c)>=2**(4*c)*K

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
def gaussian(n,k):
    if k<0 or k>n:return 0
    if k==0 or k==n:return 1
    return gaussian(n-1,k-1)+2**k*gaussian(n-1,k)
@cache
def count(k,non,mode,extra):
    if k<0:return 0
    answer=0
    for s in range(k+1):
        for t in range((k-s)//2+1):
            w=k-s-2*t
            for y in range(w//2+1):
                x=w-2*y; c=s+x
                if t==0 or (extra and t+y==1):continue
                if (mode=='strong')!=(4*c<=3*k):continue
                E=x*(s*(s+1)//2+t*t)+2*y*(s*t+t*(t+1)//2)
                E+=s*comb(x,2)+2*(s+t)*comb(y,2)+2*t*x*y
                U=0
                if x:
                    U+=gaussian(x+y-1,x-1)*2**(E-(x-1)*s-2*y*t)
                if y:
                    moving=E+x-2*t*x-2*(s+t)*(y-1)
                    A=2*s*t+t*(t+1)
                    singular=(2**s-1)*(4**t-1)
                    W=2**(moving-x)+singular*2**(moving-A)
                    U+=gaussian(x+y-1,x)*min(2**moving,W)
                if not (x+y):
                    U=1
                if mode=='class2':
                    U=2**(x*(s*(s+1)//2+t*t)+2*y*(s*t+t*(t+1)//2)+x+y)
                if non:
                    U*=(s//2+1)*2**(s*x+t*w+c)
                answer+=U
    return answer

for EXTRA, roster in ((False,range(26,80)),(True,(26,27,28,59))):
 for a in roster:
    b=a-2
    L=sum(core_types_remaining(b,d)*(2**(2*d)+(2**d*(2**(b-d)+1) if EXTRA else 0))
          for d in range(1,b+1))
    k,l=dyadic_parameters(a+2)
    Y=good(k,l,0)
    Z=gl(k)*gl(l)
    U=sum(count(a-j,bool(j),mode,EXTRA) for j in (0,1) for mode in ('strong','class2'))
    assert Y>=4*L*Z and Y>=4*U*Z
    print("JOINT",a,int(EXTRA),(Y//Z).bit_length()-1,L.bit_length(),U.bit_length())
print("NEAR-DYADIC-JOINT-CENTRAL-FRATTINI-58-ROWS-EXACT-PASS")
