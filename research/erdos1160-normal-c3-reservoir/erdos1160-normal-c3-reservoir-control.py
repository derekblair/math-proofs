"""Exact rank decomposition for the normal-C3 no-marker reservoir."""
from functools import cache
from math import prod
KNOWN=[1,1,2,5,14,51,267,2328,56092,10494213,49487367289]
END1024=[0,1,9122,789829,8844836,754066184,48760467954,49487364310,49487367275,49487367288,49487367289]
assert END1024[-1]==KNOWN[-1]
@cache
def gl(d):
    return prod(2**d-2**i for i in range(d))
def gauss4(s):
    return prod(2**s-2**i for i in range(4))//gl(4)
def good(k,l,e):
    # k: Frattini rank. l: central kernel dimension. e: inflation kernel upper.
    N=k*(k+1)//2
    if not k or N<=e:return 0
    U=2**(l*N)
    polarity=(2**k-1)*(1+(2**l-1)*(2**(k-1)-1))*2**(l*(N-k+1))
    dependence=(2**l-1)*2**((l-1)*N+e)
    return max(0,U-polarity-dependence)
def high(b,d):
    e=b-d
    if d>=5 and d*(d+1)//2-e>=6 and d*d+10*d-8*b-19>=1:
        return True
    # Gaussian denominator covers unmarked E4 kernels. 4 = 2x coverage * 2 ambient pair orbits.
    if d<3 or d*(d+1)//2-e<4:return False
    return good(d,4,e)>=4*2**(4*e)*gl(4)*gl(d)*gauss4(b+4-d)
def core_types(b,d):
    U=2**(d*b*(b-d)//2)
    for j in range(d,min(b,10)+1):
        R=END1024[d]-END1024[d-1] if j==10 else KNOWN[j]
        U=min(U,R*2**((b-j)*d*(b+j-d)//2))
    return U
def dyadic_parameters(m):
    z=(-3,-2,-1)[m%3];l=(m-z)//3;k=m-l
    return k,l
win=[]
for b in range(5,288):
    D=[d for d in range(1,b+1) if not high(b,d)]
    # Large b has no need for classified dyadic inputs.
    L=sum((core_types(b,d) if b<=25 else 2**(d*b*(b-d)//2))*2**(2*d) for d in D)
    k,l=dyadic_parameters(b+4)
    X=good(k,l,0)
    if X>=2*L*gl(k)*gl(l):
        win.append(b)
        margin=X.bit_length()-(2*L*gl(k)*gl(l)).bit_length()
        print("FINITE",b,b+2,len(D),margin)
assert win==list(range(5,15))+[164,165]+list(range(170,288))
print("WIN",win)
# Pure analytic tail from b>=288: d>b/6 implies the high test. Low d gives 5b^3/72+4b/3 bits.
# Q(b+4)-2 minus the low exponent, with denominator 216.
Q=lambda b:b**3+96*b**2-288*b-944
assert Q(288)>0
assert 3*288**2+192*288-288>0
assert 6*288+192>0
print("NORMAL-C3-RESERVOIR-EXACT-PASS")
