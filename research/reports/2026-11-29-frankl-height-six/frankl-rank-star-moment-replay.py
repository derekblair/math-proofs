"""Exact fixed-rank star moment checks with projective-plane examples."""
from fractions import Fraction as F
from itertools import product, combinations

def points(q):
    return [(1,a,b) for a,b in product(range(q),repeat=2)] + [(0,1,a) for a in range(q)] + [(0,0,1)]
def replay(q):
    V=points(q);m=len(V);assert m==q*q+q+1
    rows=[frozenset(i for i,w in enumerate(V) if sum(a*b for a,b in zip(v,w))%q==0) for v in V]
    assert len(set(rows))==m and all(len(A)==q+1 for A in rows)
    assert all(len(A&B)==1 for A,B in combinations(rows,2))
    G=[frozenset()] + [frozenset((i,)) for i in range(m)] + rows
    assert len(set(G))==len(G)
    stars=[frozenset(j for j,A in enumerate(G) if i in A) for i in range(m)]
    assert all(len(S)==q+2 for S in stars)
    assert all(len(S&T)==1 for S,T in combinations(stars,2))
    a=F(q+2,len(G));p=m*a**3
    assert p<=a/4+2*a*a if a<=F(1,8) else True
    return F(p-a/4,a*a)
def asymptotic(q):
    m=q*q+q+1;M=2*m+1
    # (P - alpha/4)/alpha^2 = [4m(q+2)^2 - M^2]/[4M(q+2)].
    # Numerator and denominator polynomials have leading coefficients 12 and 8.
    n=4*m*(q+2)**2-M*M;d=4*M*(q+2)
    assert n==12*q**3+20*q*q+20*q+7
    assert d==8*q**3+24*q*q+28*q+24
    a=F(q+2,M)
    assert (F(n,d)-F(3,2))/a == -F(16*q*q+22*q+29,4*(q+2)**2)
    return F(n,d)
for q in (2,3,5,7,11,17):
    assert replay(q)==asymptotic(q)
    print(q,asymptotic(q))

from random import Random
rng=Random(147)
for j in range(300):
    M=rng.randrange(64,161);m=rng.randrange(1,M)
    k=rng.randrange(1,M//8+1);used=set();stars=[]
    for i in range(m):
        for _ in range(40):
            labels=tuple(sorted(rng.sample(range(M-m),rng.randrange(min(k,M-m+1)))))
            E=set(combinations(labels,2))
            if not(E&used):
                used|=E;stars.append(labels);break
        else:stars.append(())
    x=F(m,M);b=F(1,M);a=max(len(S)+1 for S in stars)*b;A=a-b
    assert all(len(set(S)&set(T))<=1 for S,T in combinations(stars,2))
    P1,P2,P3=(sum((len(S)*b)**j for S in stars) for j in (1,2,3))
    P=sum(((len(S)+1)*b)**3 for S in stars)
    assert P==P3+3*b*P2+3*b*b*P1+x*b*b
    if P3:
        assert P3*P3/(1-x)<=(A*A-A*b)*P3+b*P2*P2
        assert P3<=(1-x)*(x*A+A*A-A*b)
    assert P2-b*P1<=(1-x)*(1-x-b)
    assert P<=a/4+2*a*a
    if a<=F(1,16):assert P<=a/4+F(3,2)*a*a+28*a**3
print("300 exact linear incidence families and six literal projective-plane closures")
