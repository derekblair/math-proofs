"""Finite joint defect-two bridge, based on the all-gap stabilizer check."""
from functools import cache
from math import prod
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
    K=(2 if d==k else 1)*gl(4)*gauss4(b+4-d)*alpha(d,c,kind)*(2**(b-d+1)+3)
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
for b in range(78,197):
    D=[(d,U) for d in range(1,b+1) if (U:=core_types_remaining(b,d))]
    L=sum(U*(2**(2*d)+2**d*(2**(b-d)+1)) for d,U in D)
    k,l=dyadic_parameters(b+4)
    X=good(k,l,0)
    required=4*L*gl(k)*gl(l)
    assert X>=required,(b,X.bit_length()-required.bit_length())
    print("FINITE",b,b+2,len(D),X.bit_length()-required.bit_length())
for b in range(197,288):
    D=[d for d in range(1,b+1) if not (
        d>=5 and d*(d+1)//2-(b-d)>=6 and d*d+11*d-9*b-22>=0)]
    U=max(d*b*(b-d)//2+max(2*d,b+1)+1 for d in D)+(len(D)-1).bit_length()
    k,l=dyadic_parameters(b+4)
    E=k*(k+1)*l//2-k*k-l*l
    assert E-1>=U+2,(b,E-1,U)
    print("COARSE",b,b+2,len(D),E-1-U)
print("DEFECT-TWO-JOINT-210-ROWS-EXACT-PASS")
