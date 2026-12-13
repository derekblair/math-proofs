"""Small exact nonrealizable liability for the unilateral pin relaxation."""
from itertools import permutations,combinations
from fractions import Fraction as F
T=tuple(range(3))
E=(1,2,4,3,5,6)   # omission types: 0,1,2,01,02,12
STAR=[sum(1<<k for k,e in enumerate(E) if e>>i&1) for i in T]
PAIR=56
X={(0,0):509119,(1,0):467868,(8,0):145462,(8,8):490936,
   (16,16):224012,(24,16):148871,(25,8):2595800,
   (40,32):840751,(48,16):412386}
def sub(k):
    i=k
    while True:
        yield i
        if not i:return
        i=(i-1)&k
def good(I):
    return any(not I&~S for S in STAR)
def W(I,J):
    return sum(v for (m,n),v in X.items() if not m&~I and not n&~J)
def harmonic(A,B,C):
    d=A*B-C*(A+B)
    return d<=0 or d*d<=4*C*C*A*B
checks=set()
for C in range(64):
    if not good(C):continue
    for A in sub(63^C):
        B=63^C^A
        if not A or not B or A>B:continue
        I,J=A|C,B|C
        L,M,W0=W(I,0),W(J,0),W(C,0)
        assert (L-W0)*(M-W0)<=W0*W0
        if (C&PAIR).bit_count()<=1:
            assert harmonic(W(I,I&PAIR),W(J,J&PAIR),W(C,C&PAIR))
        for q in (8,16,32):
            if q&C: assert harmonic(W(I,q),W(J,q),W(C,q))
        checks.add((C,A,B))
for I in range(64):
    if not good(I):continue
    for a,b in combinations([q for q in (8,16,32) if q&I],2):
        W0=W(I,0)
        assert (W(I,a)-W0)*(W(I,b)-W0)<=W0*W0
for i,j in permutations(T,2):
    if i==j:continue
    p=1<<E.index((1<<i)|(1<<j))
    a,b=W(STAR[i],p),W(STAR[j],p);s=W(STAR[i],0);c=W(0,0)
    assert a*a*c<=4*(c+s)**2*b
P=list(combinations(T,2));zs=[0]*3;Z=pin=0
for w in permutations(T):
    i,j,k=w; p=1<<E.index((1<<i)|(1<<j))
    for (m,n),mass in X.items():
        if m&~STAR[i] or n&~p:continue
        Z+=mass
        for a,(x,y) in enumerate(P):zs[a]+=(2*(w.index(x)<w.index(y))-1)*mass
        if m and i==2 or n and j==2:pin+=mass
assert min(zs)*3>Z and 6*pin>Z
p12=32
d12=W(STAR[1],p12)-W(STAR[1],0)
d21=W(STAR[2],p12)-W(STAR[2],0)
K=W(p12,p12)-W(p12,0)
assert d12>0 and d21==K==0
print('exact synthetic mass',Z,'worse canonical bias',F(min(zs),Z),'pin2',F(pin,Z),
      'partitions',len(checks),'D12,D21,pure12',d12,d21,K)
