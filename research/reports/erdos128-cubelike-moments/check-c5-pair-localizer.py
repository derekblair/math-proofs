"""Exact obstruction and remedy on the balanced C5 blow-up."""
from fractions import Fraction as F
from itertools import product
E = [(i,(i+1)%5) for i in range(5)]
N = [{(i+1)%5,(i-1)%5} for i in range(5)]
e = F(1,5)
def quantities(a):
    s=sum(a)/5
    Q=sum((a[u]-s)*(a[v]-s) for u,v in E)/25
    D=sum(a[u]+a[v]-2*s for u,v in E)/25
    assert D==0
    return s,Q
def optimum(A):
    s,Q=quantities([F(i in A) for i in range(5)])
    return min(e/4,e/4+Q/(4*max(s,1-s)**2))
lower=None
A=[]
C=F(253,10000)
t=F(1,20)
for u,v in product(range(5),repeat=2):
    profile=[int(i in N[u])+2*int(i in N[v]) for i in range(5)]
    for m in range(16):
        value=optimum({i for i,p in enumerate(profile) if m>>p&1})
        lower=value if lower is None else min(lower,value)
    if v in N[u]:
        continue
    a=[{0:F(1),1:F(1,2)}.get(j,F(0)) for j in profile]
    s,Q=quantities(a)
    h=(1+1/(2*t))*(s-F(1,2))**2+F(1,4)+t/2
    weight=F(sum(j in (1,2) for j in profile),5)
    if u==v:
        assert weight==0
    else:
        assert s==F(1,2) and Q==-F(3,100) and weight==F(2,5)
    A.append(weight*(Q+(e-4*C)*h)/25)
assert lower==F(1,36)
assert sum(A)==-F(283,625000)
for u,v,w,z in product(range(5),repeat=4):
    if v in N[u] and z in N[w]:
        assert any(y in N[x] for x in (u,v) for y in (w,z))
print('All 400 two-root binary profile tests:',lower)
print('Localized continuous pair coefficient at 0.0253:',sum(A))
