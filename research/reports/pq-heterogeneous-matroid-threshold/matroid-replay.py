"""Rational controls for the rank/box capacity lemma and base-edge rounding."""
from fractions import Fraction as F
from random import Random

def sub(A):
    u=A
    while True:
        yield u
        if not u:return
        u=(u-1)&A

def binary_rank(A,v):
    piv={}
    for i,x in enumerate(v):
        if A>>i&1:
            while x:
                j=x.bit_length()
                if j not in piv:piv[j]=x;break
                x^=piv[j]
    return len(piv)

def sums(x):
    z=[F(0)]*(1<<len(x))
    for A in range(1,len(z)):
        b=A&-A;z[A]=x[b.bit_length()-1]+z[A^b]
    return z

def capacities(r,s):
    S=sums(s)
    T=[min(r[B]+S[A^B]for B in sub(A))for A in range(len(r))]
    x=[T[(1<<(i+1))-1]-T[(1<<i)-1]for i in range(len(s))]
    assert all(0<=a<=b for a,b in zip(x,s))
    assert all(a<=b for a,b in zip(sums(x),r))
    assert sum(x)==min(r[A]+S[(len(r)-1)^A]for A in range(len(r)))
    return x

def rounding(x,r):
    n=len(x);k=r[-1];out={};moves=0
    def go(y,w):
        nonlocal moves
        frac=[i for i,z in enumerate(y)if z not in (0,1)]
        if not frac:
            A=sum(1<<i for i,z in enumerate(y)if z)
            assert A.bit_count()==k==r[A]
            out[A]=out.get(A,F(0))+w
            return
        sy=sums(y)
        for a,i in enumerate(frac):
            for j in frac[a+1:]:
                up=y[j];dn=y[i]
                for A,v in enumerate(sy):
                    if A>>i&1 and not(A>>j&1):up=min(up,r[A]-v)
                    if A>>j&1 and not(A>>i&1):dn=min(dn,r[A]-v)
                if up<=0 or dn<=0:continue
                moves+=1
                for d,w1 in ((up,dn/(up+dn)),(-dn,up/(up+dn))):
                    z=y[:];z[i]+=d;z[j]-=d
                    assert all(0<=a<=b for a,b in zip(sums(z),r))
                    go(z,w*w1)
                return
        raise AssertionError(frac)
    go(x,F(1))
    assert sum(out.values())==1
    assert [sum(v for A,v in out.items()if A>>i&1)for i in range(n)]==x
    return moves

def main():
    rng=Random(331);total=passed=nodes=0
    for n in range(2,8):
      for _ in range(45):
        kind=rng.randrange(3);vs=[rng.randrange(16)for _ in range(n)]
        k=rng.randrange(1,n+1);groups=[rng.randrange(3)for _ in range(n)]
        if kind==0:r=[binary_rank(A,vs)for A in range(1<<n)]
        elif kind==1:r=[min(k,A.bit_count())for A in range(1<<n)]
        else:r=[len({g for i,g in enumerate(groups)if A>>i&1})for A in range(1<<n)]
        k=r[-1]
        bases=[A for A in range(1<<n)if A.bit_count()==r[A]==k]
        if rng.randrange(3):
            weight=[rng.choice(bases)for _ in range(3)]
            s=[max(F(rng.randrange(9),8),F(sum(A>>i&1 for A in weight),3))
               for i in range(n)]
        else:s=[F(rng.randrange(9),8)for _ in range(n)]
        z=capacities(r,s);S=sums(s);N=(1<<n)-1
        yes=all(v+r[N^A]>=k for A,v in enumerate(S))
        assert (sum(z)==k)==yes
        if yes:nodes+=rounding(z,r);passed+=1
        total+=1
    p=F(7,10)
    for A in range(16):
        assert p**A.bit_count()<=F(1,2**min((A&3).bit_count(),(A&12).bit_count()))
    assert (1-(1-p)**2)**2==F(8281,10000)>F(3,4)
    print(total,"rank/box checks;",passed,"feasible cap points;",nodes,
          "exact exchange-rounding moves; strict rational nonmatroid separator")
if __name__=="__main__":main()
