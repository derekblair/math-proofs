from fractions import Fraction as F
from decimal import Decimal, localcontext
from itertools import product
from math import gcd

def above(a):
    P=F(1,5)/a
    Q=F(9,25)/(F(18,25)-a)
    # Compare 1+sqrt(P) to sqrt(Q) by exact squaring.
    d=Q-P-1
    return d<=0 or d*d<4*P

def main():
    a,b=F(57,100),F(58,100)
    assert above(a) and not above(b)
    for _ in range(130):
        m=(a+b)/2
        if above(m):a=m
        else:b=m
    assert b-a<F(1,2**130)
    root_candidates=[F(n,d) for n,d in product((1,5),range(1,19)) if 18%d==0 and gcd(n,d)==1]
    assert not any(F(5,9)<u<F(3,5) for u in root_candidates)
    assert F(20,57)<F(3,5)**2 and F(10,29)>F(5,9)**2
    left,right=F(14,100),F(15,100)
    assert 2*left/F(18,100)>F(6,5)**2 and 2*right/F(18,100)<F(13,10)**2
    assert 20*F(57,100)>F(33,10)**2
    with localcontext() as ctx:
        ctx.prec=32
        rd=Decimal(a.numerator)/Decimal(a.denominator)
        print(f'130 exact bisection steps; {len(root_candidates)} reduced positive candidates excluded; aggregate root ~{rd}')
if __name__=='__main__':main()

def euclid37():
    p=37
    def trim(A):
        A=[a%p for a in A]
        while A and not A[-1]: A.pop()
        return A
    def sub(A,B):
        return trim([(A[i] if i<len(A) else 0)-(B[i] if i<len(B) else 0)
                     for i in range(max(len(A),len(B)))])
    def mul(A,B):
        T=[0]*(len(A)+len(B)-1)
        for i,a in enumerate(A):
            for j,b in enumerate(B): T[i+j]=(T[i+j]+a*b)%p
        return trim(T)
    def rem(A,B):
        T=trim(A)
        while len(T)>=len(B):
            d=len(T)-len(B)
            f=T[-1]*pow(B[-1],-1,p)%p
            T=sub(T,[0]*d+[f*x for x in B])
        return T
    P=trim([-5,-10,4,36,18]);a=[1];b=[0,1];n=p*p
    while n:
        if n%2:a=rem(mul(a,b),P)
        b=rem(mul(b,b),P);n//=2
    H=sub(a,[0,1])
    assert H==[20,17,24,9]
    R=rem(P,H);S=rem(H,R);T=rem(R,S)
    assert R==[34,22,2] and S==[0,23] and T==[34]
    print('mod-37 exact Frobenius remainder and unit gcd verified')
if __name__=='__main__':euclid37()
