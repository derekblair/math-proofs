from itertools import combinations_with_replacement, product
from fractions import Fraction as F
from math import prod

def cut(q, n, r, s):
    eps=F(1,100*n)
    if q==3:
        d=(F(693,2197),F(1452,2197))
        assert d[0]<F(1,3) and d[1]<F(2,3)
        a,b=F(1089,2197),F(11,13)
    else:
        d=lambda i:F(i,q)
        assert d(q-1)==F(q-1,q)
        a,b=F(4,3*q),1-F(1,q*q)
    assert tuple(x+y for x,y in zip(r,s))==(q+1,)*len(r)
    assert len(r)<=n
    max_other=eps/(q-1)
    assert 0<max_other<=1-eps<1
    assert a*(1-eps)**(n-len(r))+b>F(q+1,q)

checked=0
for n in range(3,101):
    cut(3,n,(1,2,1),(3,2,3))
    checked+=1
for q in range(4,201):
    A=[F(0)]+[F(i*(q+1),q*(i+1)) for i in range(1,q+1)]
    B=[F(0)]+[F(i+1,q+1) for i in range(1,q+1)]
    for C in (A,B):
        gaps=[y-x for x,y in zip(C,C[1:])]
        assert len(gaps)==q and gaps==sorted(gaps,reverse=True) and min(gaps)>0 and sum(gaps)==1
    assert all(A[i]*B[i]==F(i,q) for i in range(1,q+1))
    for n in (2,3,5,20,100):
        cut(q,n,(2,1),(q-1,q))
        checked+=1

checked_binary=0
grid=[F(i,10) for i in range(5,11)]
for n in range(1,7):
    for x in combinations_with_replacement(grid,n):
        if prod(x)>F(1,2): continue
        b=[(1-q)*prod(x[:i]) for i,q in enumerate(x)]
        a=[v/(2*sum(b)) for v in b]
        for flags in product((0,1),repeat=n):
            assert sum(y for y,f in zip(a,flags) if f)<=1-prod(q for q,f in zip(x,flags) if f)
            checked_binary+=1
print(f'{checked} exact full-support two-cut certificates; {checked_binary} exact binary subset constraints')
