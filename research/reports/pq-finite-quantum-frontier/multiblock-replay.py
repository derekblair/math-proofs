"""Rational replay of the exact symmetric stochastic-order threshold."""
from fractions import Fraction as F
from math import comb,prod
from itertools import product
from random import Random

def binom(n,p):
    return [comb(n,i)*p**i*(1-p)**(n-i) for i in range(n+1)]

def common_quantile(A,B):
    X=A[:];Y=B[:];i=j=0;out={}
    while i<len(X) and j<len(Y):
        z=min(X[i],Y[j])
        if z:out[i,j]=z
        X[i]-=z;Y[j]-=z
        i+=not X[i];j+=not Y[j]
    assert sum(out.values())==1
    return out

def arc_pairs(P):
    start=[F(0)]
    for p in P:start.append(start[-1]+p)
    W={}
    for i,j in product(range(len(P)),repeat=2):
        z=sum(max(F(0),min(start[i+1],start[j+1]+u)-max(start[i],start[j]+u))
              for u in (F(1,2),F(-1,2)))
        if z:W[i,j]=z
    assert all(sum(W.get((i,j),0)for j in range(len(P)))==p for i,p in enumerate(P))
    assert all(j!=i and W[j,i]==w for (i,j),w in W.items())
    per={}
    for (i,j),w in W.items():
        k=((i^j)&-(i^j)).bit_length()-1
        per[k,(i>>k)&1]=per.get((k,(i>>k)&1),0)+w
    assert all(per.get((k,0),0)==per.get((k,1),0) for k,_ in per)

def fourier_one_reveal(C):
    n=len(C); V=range(1<<n); assigned=[[]for _ in C]
    for s in range(1,1<<n):
        j=(s&-s).bit_length()-1
        assigned[j].append((s,prod(C[i]for i in range(n)if s>>i&1)))
    lam=[sum(c for _,c in row)for row in assigned];lam[0]+=1-sum(lam)
    assert min(lam)>=0
    W=[[F(1,1<<n)*(lam[j]+sum(c*(-1)**((s&v).bit_count())for s,c in row))
       for v in V]for j,row in enumerate(assigned)]
    for v in V:
        assert all(row[v]>=0 for row in W)
        assert sum(row[v]for row in W)==prod((1+c*(-1)**(v>>i&1))/2 for i,c in enumerate(C))
    for j,row in enumerate(W):
        for v in V:
            assert row[v]+row[v^(1<<j)]==lam[j]/(1<<(n-1))

def main():
    verified=possible=0
    for n in range(1,15):
      for k in range(n+1):
        for d in range(2,25):
          for a in range((d+1)//2,d+1):
            p=F(a,d)
            A=binom(k,F(1,2));B=binom(n,1-p)
            C=common_quantile(A,B)
            ok=all(i<=j<=i+n-k for i,j in C)
            assert ok==(p**n<=F(1,2**k))
            possible+=ok;verified+=1
    rng=Random(58);arc=0
    for d in (4,8,16):
      for _ in range(80):
        a=[rng.randrange(20)for _ in range(d)]
        if not sum(a)or 2*max(a)>sum(a):continue
        arc_pairs([F(i,sum(a))for i in a]);arc+=1
    fcases=0
    for n in range(2,8):
      for _ in range(90):
        C=[F(rng.randrange(10),14*n)for _ in range(n-1)]
        limit=2/prod(1+c for c in C)-1
        assert 0<=limit<=1
        C.append(limit*F(rng.randrange(3,11),10))
        fourier_one_reveal(C);fcases+=1
    print(verified,"exact binomial threshold instances;",possible,
          "explicit feasible quantile couplings;",arc,"unequal arc-pair partitions;",fcases,"exact heterogeneous one-reveal Fourier tables")
if __name__=="__main__":main()
