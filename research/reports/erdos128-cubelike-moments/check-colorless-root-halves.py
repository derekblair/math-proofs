"""Exact checks for the branch-free sparse-half polynomials."""
from fractions import Fraction as F
from itertools import combinations, product
from random import Random
rng = Random(128)
count = 0
def obj(edges, p):
    return sum(p[i] * p[j] for i,j in edges)
def test_case(n, edges, masses, A, t, c, r=F(1)):
    s = sum((masses[i] for i in A), F(0))
    mu = max(s,1-s)
    e = obj(edges,masses)
    z = [int(i in A)-s for i in range(n)]
    Q = sum(masses[i]*masses[j]*z[i]*z[j] for i,j in edges)
    D = sum(masses[i]*masses[j]*(z[i]+z[j]) for i,j in edges)
    plus = [w*(1+r*x/mu)/2 for w,x in zip(masses,z)]
    minus = [w*(1-r*x/mu)/2 for w,x in zip(masses,z)]
    assert sum(plus)==sum(minus)==F(1,2)
    assert all(0<=u<=w and 0<=v<=w for w,u,v in zip(masses,plus,minus))
    v1,v2=obj(edges,plus),obj(edges,minus)
    assert 4*mu*mu*(v1-e/4)==r*r*Q+r*mu*D
    assert 4*mu*mu*(v2-e/4)==r*r*Q-r*mu*D
    h=(1+1/(2*t))*(s-F(1,2))**2+F(1,4)+t/2
    assert h>=mu*mu
    L = r*r*Q+(e-4*c)*h
    if v1>c and v2>c and e>4*c:
        assert e>4*c and all(L+r*x*D>0 for x in (s,-s,1-s,s-1))
    if e>=4*c and any(L+r*x*D<=0 for x in (s,-s,1-s,s-1)):
        assert min(v1,v2)<=c
    return L
for _ in range(4096):
    n=rng.randrange(2,12)
    E=[(i,j) for i,j in combinations(range(n),2) if rng.randrange(3)==0]
    w=[rng.randrange(1,12) for i in range(n)]
    w=[F(z,sum(w)) for z in w]
    t=F(rng.randrange(1,12),20)
    c=F(rng.randrange(1,90),1000)
    A={i for i in range(n) if rng.randrange(2)}
    test_case(n,E,w,A,t,c,F(rng.randrange(0,11),10));count+=1
# Check the injected-polynomial formula by independent product sampling,
# using aggregation to avoid enormous exact Fraction loops.
ordered=[]
for _ in range(450):
    n=rng.randrange(2,10)
    E=[(i,j) for i,j in combinations(range(n),2) if rng.randrange(3)==0]
    A={i for i in range(n) if rng.randrange(2)}
    t=F(rng.randrange(1,12),20)
    c=F(rng.randrange(1,90),1000)
    w=[rng.randrange(1,12) for i in range(n)];w=[F(z,sum(w)) for z in w]
    s=sum(w[i] for i in A)
    mu=[1-s,s]
    e=[[F(0),F(0)],[F(0),F(0)]]
    for i,j in E:
        a,b=int(i in A),int(j in A)
        e[a][b]+=w[i]*w[j]/2;e[b][a]+=w[i]*w[j]/2
    z0=test_case(n,E,w,A,t,c)
    QX=F(0);U=F(0)
    for a,b,p,q in product((0,1),repeat=4):
        u=(1+1/(2*t))*(p*q-F(p+q,2)+F(1,4))+F(1,4)+t/2
        QX+=mu[p]*mu[q]*(e[a][b]*((a-p)*(b-q)+u)-4*c*mu[a]*mu[b]*u)
    assert QX==z0
    count+=1
n=16
E=[(i,j) for i,j in combinations(range(n),2) if i^j in {1,2,4,8,15}]
N=[{j for j in range(n) if i^j in {1,2,4,8,15}} for i in range(n)]
A=(N[0]|N[1])&(N[6]|N[7])
v=test_case(n,E,[F(1,n)]*n,A,F(1,20),F(1,50))
assert v==F(-79,32000)
print(count,'exact weighted checks; Clebsch margin',v)
