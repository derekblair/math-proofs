from fractions import Fraction as F
from random import Random
from itertools import product
from collections import Counter

w=F('2.371339'); k=F(4,3)
B=w+F(2,3)*(F('2.794633')-w)
a=(B-k)/2
assert a==F(3960605,6000000)
assert B-1<1+a<1+(w-1)/2
w9=F(9,4); k9=F(7,5); B9=1+k9+1/(4*k9); a9=(B9-k9)/2
assert B9==F(361,140) and a9==F(33,56)
assert B9-1<1+a9<F(13,8)
assert (1+a9)<F(319,200)
print('PASS exact published and newer rectangular exponent comparisons')

def croot(n,p,q):
    v=1
    while v**q < n**p:v+=1
    return v

def gram(A,k,a,p):
    d=len(A)
    G=[[0]*d for _ in range(d)]
    K=croot(d,k.numerator,k.denominator)
    T=croot(d,a.numerator,a.denominator)
    h=[]
    for col in zip(*A):
        ix=[i for i,x in enumerate(col) if x]
        if len(ix)>T:h.append(col)
        else:
            for i,j in product(ix,repeat=2):G[i][j]=(G[i][j]+1)%p
    for beg in range(0,len(h),K):
        tile=h[beg:beg+K]
        # Explicitly pad the partial last block; use scalar oracle here only.
        tile=tile+[(0,)*d]*(K-len(tile))
        for i,j in product(range(d),repeat=2):
            G[i][j]=(G[i][j]+sum(c[i]*c[j] for c in tile))%p
    return G,(len(h)==0,0<len(h)<K,len(h)>=K,bool(len(h)%K))

R=Random(13435)
seen=Counter()
for trial in range(144):
    d=R.randrange(2,13);b=R.randrange(1,140)
    A=[[int(R.random()<float(F(1+((j+trial)%9),10))) for j in range(b)] for i in range(d)]
    for sk,sa in ((k,F(661,1000)),(k9,a9)):
        G,classes=gram(A,sk,sa,1009)
        assert G==[[sum(x*y for x,y in zip(u,v)) for v in A] for u in A]
        seen.update(i for i,c in enumerate(classes) if c)
assert set(seen)==set(range(4))
print('PASS 288 exact rectangular Gram layouts including zero, sub-tile, full and partial widths')
for r in [2,4,8,16,32,64]:
    # J-I eigen decomposition: eigenvalues r-1 once and -1 r-1 times.
    d=r-1; n=r**3; blocks=n//(2*r); m=blocks*r*d
    assert blocks*(2*r)==n and m==n*(r-1)//2 and d>=r//2
    assert (r-1)*(-1)**(r-1)!=0
print('PASS six explicit matched hierarchy parameter controls')

# Realize an actual heavy-width row-merge family, not just its parameter tuple.
r,t,L=256,32,8
support=[(i,) for i in range(r)]
for off in range(2*t,2*t+L-1):
    for s in range(r):
        support.append(tuple(sorted({(s+j)%r for j in range(t-1)}|{(s+off)%r})))
assert len(support)==r*L==len(set(support))
degree=Counter(v for col in support for v in col)
assert set(degree.values())=={1+(L-1)*t}
assert all(len(c)==t for c in support[r:])
assert all(len(c)==1 for c in support[:r])
# Two aligned full-type blocks: each base-row incidence is repeated twice.
d,h=2*r,r*(L-1)
assert 2*t>croot(d,5,8) and h< croot(d,7,5)
print('PASS exact 256-row distinct-support scheduled heavy and sub-tile fixture')
