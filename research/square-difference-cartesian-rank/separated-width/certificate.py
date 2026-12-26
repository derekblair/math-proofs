"""Check fixed rational weighted directed-path witness and its moment bound."""
from fractions import Fraction as F
S=[(10,6),(14,6),(2,6),(10,19),(0,16),(0,19),(11,16),(0,20),(11,19),
   (11,20),(10,9),(16,10),(16,19),(10,22),(17,10),(16,22),(17,19),(14,9),
   (17,22),(14,22),(2,9),(2,22),(16,12),(0,5),(1,12),(11,5),(17,12)]
R=[
 ([0,1,2,5,7,9,11,12,16,18,19,21,23,25],101000),
 ([0,1,2,5,7,9,11,14,16,17,20,21,23,25],111054),
 ([0,1,2,5,8,9,11,12,15,18,19,21,23,25],72916),
 ([0,1,2,5,8,9,11,12,16,17,20,21,23,25],8711),
 ([0,1,2,5,8,9,11,14,16,18,19,21,23,25],2830),
 ([0,1,2,5,7,9,11,12,15,22,24,26],178235),
 ([4,6,8,9,11,14,16,17,20,21,23,25],276404),
 ([0,3,5,8,9,11,12,15,22,24,26],29426),
 ([0,3,10,13,15,18,19,21,23,25],20437),
 ([0,3,10,13,15,18,19,24,26],198985),
]
P=(19,23)
Q=[{x*x%p for x in range(p)} for p in P]
L=sum(v for path,v in R)
assert L==999998
cs=[0]*len(S)
for path,v in R:
    assert v>0
    assert len(path)==len(set(path)) and all(0<=i<len(S) for i in path)
    assert all(all((S[j][k]-S[i][k])%P[k] in Q[k] for k in (0,1))
               for i,j in zip(path,path[1:]))
    for i in path: cs[i]+=v
assert min(cs)==207661 and max(cs)<=L

def ln_reduced(x):
    z=(x-1)/(x+1)
    assert 0<=z<=F(1,3)
    b=2*sum((z**(2*k+1)/F(2*k+1) for k in range(24)),F(0))
    # Round outward to keep subsequent exp computations compact.
    T=10**24
    lo=b*T
    hi=(b+2*z**49/F(49)/(1-z*z))*T
    return F(lo.numerator//lo.denominator,T),F(hi.numerator//hi.denominator+1,T)

L2,U2=ln_reduced(F(2))
def ln(x):
    assert x>=1
    k=0
    while x>=2:
        k+=1
        x/=2
    lo,hi=ln_reduced(x)
    return lo+k*L2,hi+k*U2

def exp_upper(x):
    assert 0<=x<=1
    u=F(1)
    q=u
    for i in range(1,20):
        u*=x/i
        q+=u
    # First omitted term is u*x/20, and later ratios are <= x/21.
    return q+u*x/20/(1-x/21)

f=F("0.0681150585658841330427119")
a=F(473797394875551,625000000000000)
moment=sum((exp_upper(f/(1-f)*ln(F(L,c))[1]) for c in cs),F())
assert moment<F("28.81")
assert (1-f)*ln(F("28.81"))[1]<ln(F(23))[0]
assert (2*a-1)*ln(F(437))[0]>ln(F(23))[1]
print("verified",len(R),"weighted paths; coverage numerator",min(cs),"through",max(cs),"denominator",L)
print("powered sum < 28.81; uneven moment < 23; current threshold > 23")
