"""Exact rational dual compression and bias-product rounding on finite cubes."""
from fractions import Fraction as F
from math import prod
from itertools import combinations,product
from random import Random

def mul_pmf(p):
    return [prod(x if not(z>>i&1)else 1-x for i,x in enumerate(p))for z in range(1<<len(p))]

def expect(f,p):return sum(a*b for a,b in zip(f,mul_pmf(p)))

def projected(f,C):
    v={}
    for z,x in enumerate(f):
        a=z&C;v[a]=max(v.get(a,x),x)
    return F(sum(v.values()),len(v))

def compress(f,i):
    f=list(f)
    for z,x in enumerate(f):
        if z>>i&1:continue
        j=z^(1<<i);y=f[j]
        f[z],f[j]=max(x,y),min(x,y)
    return f

def raise_boundary(p,target):
    p=p[:]
    for i,x in enumerate(p):
        a=prod(p[:i]+p[i+1:])
        z=target/a
        if z<=1:
            assert z>=x;p[i]=z
            assert prod(p)==target
            return p
        p[i]=F(1)
    raise AssertionError(p)

def down(p,q):return (p*q,p,q,p+q-p*q)

def round_to_fair(p,target):
    support={};checks=0
    def go(p,v):
        nonlocal checks
        idx=[i for i,x in enumerate(p)if F(1,2)<x<1]
        if not idx:
            z=sum((1<<i)for i,x in enumerate(p)if x==F(1,2))
            support[z]=support.get(z,F(0))+v
            return
        assert len(idx)>=2
        i,j=idx[:2];a,b=p[i],p[j];Z=a*b
        lo=max(F(1,2),Z);hi=min(F(1),2*Z)
        assert lo<a<hi
        r=(hi-a)/(hi-lo)
        old=down(a,b);A=down(lo,Z/lo);B=down(hi,Z/hi)
        assert A[0]==old[0]==B[0]
        assert all(x<=r*y+(1-r)*z for x,y,z in zip(old,A,B))
        checks+=1
        for z,w in ((lo,r),(hi,1-r)):
            q=p[:];q[i]=z;q[j]=Z/z;assert prod(q)==target
            go(q,w*v)
    go(p,F(1))
    assert sum(support.values())==1
    return support,checks

def main():
    rng=Random(11322);ncomp=nodes=boards=hetero=0
    for n in range(2,9):
      full=(1<<n)-1
      for _ in range(75):
        p=[F(rng.randrange(10,21),20)for _ in range(n)]
        ks=[k for k in range(n+1)if prod(p)<=F(1,2**k)]
        k=rng.choice(ks);target=F(1,2**k)
        C=[sum(1<<i for i in A)for A in combinations(range(n),k)]
        f=[rng.randrange(-40,41)for _ in range(1<<n)]
        e0=expect(f,p);s0=max(projected(f,a) for a in C)
        for i in range(n):
            g=compress(f,i)
            assert expect(f,p)<=expect(g,p)
            assert all(projected(g,a)<=projected(f,a)for a in C)
            f=g;ncomp+=len(C)
        assert all(f[z]>=f[z|1<<i]for z,i in product(range(1<<n),range(n))
                   if not z>>i&1)
        q=raise_boundary(p,target)
        X,t=round_to_fair(q,target);nodes+=t
        assert all((a&full).bit_count()==k for a in X)
        e=F(0)
        for a,w in X.items():
            # Unselected zero bits really attain the projected support.
            v=F(sum(f[z] for z in range(1<<n)if z&a==z),2**k)
            assert v==projected(f,a)
            e+=w*v
        assert e0<=expect(f,p)<=expect(f,q)<=e<=s0
        boards+=1;hetero+=len(set(q))>1 and 1<k<n-1
    print(boards,"exact threshold cascades;",hetero,"heterogeneous intermediate budgets;",
          nodes,"exact pair rounds;",ncomp,"individual dual compression inequalities")
if __name__=="__main__":main()
