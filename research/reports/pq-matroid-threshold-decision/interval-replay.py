"""Exact interval precision and sign checks; exhaustive tiny oracle only."""
from fractions import Fraction as F
from math import prod
from random import Random

def interval(x,m):
    acc=sum((2*x**(2*j+1)/F(2*j+1)for j in range(m)),F(0))
    tail=2*x**(2*m+1)/((2*m+1)*(1-x*x))
    return acc,acc+tail

def bounds(p,n,b):
    eps=F(1,n*2**(n*b+3))
    bits=n*b+n.bit_length()+8
    S=1<<bits
    a=(1-p)/(1+p)
    m=bits
    v,V=interval(a,m);t,T=interval(F(1,3),m)
    lo,hi=v/T,V/t
    z=F(-(-hi.numerator*S//hi.denominator),S)
    assert lo<=hi<=z and z-lo<=eps
    return z

def rank(A,v):
    piv={}
    for i,x in enumerate(v):
        if A>>i&1:
            while x:
                j=x.bit_length()
                if j not in piv:piv[j]=x;break
                x^=piv[j]
    return len(piv)

def verify(p,rv):
    n=len(p);N=(1<<n)-1;k=rv[N]
    b=max(x.denominator.bit_length() for x in p)
    ss=[bounds(x,n,b)for x in p]
    no=near=0;h=[]
    for B in range(N+1):
        m=[i for i in range(n)if not(B>>i&1)]
        R=(1<<(k-rv[B]))*prod(p[i]for i in m)
        approx=rv[B]+sum(ss[i]for i in m)-k
        assert (R>1)==(approx<0)
        h.append(approx)
        no+=R>1;near+=R==1
    return no,near

def main():
    rng=Random(88151);all_cases=cnt=equal=0
    for n in range(2,8):
      for _ in range(90):
        p=[F(rng.randrange(16,33),32)for _ in range(n)]
        if rng.randrange(3)==0:
            i=rng.randrange(n);p[i]=F(1,2)+F(rng.randrange(1,16),1<<36)
        k=rng.randrange(1,n+1);v=[rng.randrange(16)for _ in range(n)]
        t=rng.randrange(3);groups=[rng.randrange(3)for _ in range(n)]
        if t==0:r=[min(k,A.bit_count())for A in range(1<<n)]
        elif t==1:r=[rank(A,v)for A in range(1<<n)]
        else:r=[len({g for i,g in enumerate(groups)if A>>i&1})for A in range(1<<n)]
        a,b=verify(p,r);cnt+=a;equal+=b;all_cases+=len(r)
    for e in (10,25,50,90):
        # A violating load just barely above the exact rational atom boundary.
        p=[F(1,2)+F(1,1<<e),F(1)]
        assert verify(p,[0,1,1,1])[0]>0
    print(all_cases,"exact rank/product sign comparisons;",cnt,"negative cuts;",equal,
          "exact equalities; additional near-boundary inputs through 90 bits")
if __name__=="__main__":main()
