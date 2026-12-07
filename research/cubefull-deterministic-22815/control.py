from fractions import Fraction
from math import gcd,prod
from random import Random
rng=Random(82341)
def primes(B):
    return [p for p in range(2,B+1) if all(p%j for j in range(2,int(p**.5)+1))]
def layers(a):
    T=[a]
    while len(T[-1])>1:
        x=T[-1]
        T.append([x[i]*x[i+1] if i+1<len(x) else x[i] for i in range(0,len(x),2)])
    return T
def residues(a,T):
    x=[a%T[-1][0]]
    for y in reversed(T[:-1]):
        x=[x[i//2]%b for i,b in enumerate(y)]
    return x
def val4(K,T,P):
    a,b,c=[list(map(gcd,K,residues(P**i,T))) for i in (3,4,5)]
    assert all(y*y%(x*z)==0 for x,y,z in zip(a,b,c))
    return [y*y//(x*z) for x,y,z in zip(a,b,c)]
def valuation(n,p):
    e=0
    while n%p==0:
        n//=p;e+=1
    return e
def accept(alpha,beta,sign):
    if not beta:return None
    u=-Fraction(alpha,beta)*sign
    return u.numerator if u>0 and u.denominator==1 else None
bounds=[11,29,47,73,101]
lengths=[1,2,7,12,128,129]
row=0;malformed=0;dups=0;exact=0;groups={}
for B in bounds:
    small=primes(B);big=primes(2*B+17)[len(small):]
    lab=[]
    for sub in lengths:
        for i in range(sub):
            if i%17==0:
                a,b=1,1
            else:
                choose=[p for p in small if rng.randrange(4)==0]
                a=prod(choose)
                cand=[p for p in small+big if p not in choose]
                b=prod(p**rng.choice((1,2,4,8)) for p in cand if rng.randrange(5)==0)
            assert gcd(a,b)==1
            K=a**4*b**3
            alpha,beta,sign=(-3*K,3,1) if i%2 else (3*K,3,-1)
            lab.append((alpha,beta,sign,a,b))
            if i%7==0:lab.append((alpha,beta,sign,a,b));dups+=1
            if i%11==0:
                lab.extend([(K,3,1,None,None),(1,2,-1,None,None),(K,0,1,None,None)])
        for i in range(2):
            # arbitrary accepted symbolic records may have other prime valuations, even wrong shape
            u=prod(p**rng.randrange(0,13) for p in small if rng.randrange(3)==0)
            lab.append((-u,1,1,None,None))
    groups[B]=lab
# Interleave distinct boxes, then compute a single P using the largest B.
M=max(bounds);P=prod(primes(M));records=[]
for i in range(max(map(len,groups.values()))):
    for B,L in groups.items():
        if i<len(L):
            alpha,beta,sign,a,b=L[i];K=accept(alpha,beta,sign)
            if K is not None:records.append((K,a,b))
            else:malformed+=1
K=[x[0] for x in records];T=layers(K); A=val4(K,T,P)
for (K,a,b),q in zip(records,A):
    assert q==prod(p for p in primes(M) if valuation(K,p)==4)
    if a is not None:assert q==a and K//q**4==b**3;exact+=1
    row+=1
print(dict(interleavedBoxes=len(groups),rows=row,canonical=exact,duplicateRecords=dups,rejectedMalformed=malformed,differentPowerResidues=3))
