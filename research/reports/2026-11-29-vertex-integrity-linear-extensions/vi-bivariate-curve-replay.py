#!/usr/bin/env python3
"""Exact divisions for a known two-parameter marked cube integral."""
from collections import defaultdict
from math import comb,factorial

Z=(0,0)
U={(1,0):1}
Z1={(0,1):1}
Z3={(0,3):1}


def const(c):return {Z:c} if c else {}


def add(*P):
    out=defaultdict(int)
    for a in P:
        for m,c in a.items():out[m]+=c
    return {m:c for m,c in out.items() if c}


def scale(P,s):return {m:s*c for m,c in P.items() if s*c}


def mul(P,Q):
    out=defaultdict(int)
    for (i,j),a in P.items():
        for (u,v),b in Q.items():out[i+u,j+v]+=a*b
    return {m:c for m,c in out.items() if c}


def times(*P):
    ret=const(1)
    for x in P:ret=mul(ret,x)
    return ret


def power(P,n):return times(*([P]*n))


def fall(P,n):return times(*(add(P,const(-j)) for j in range(n)))


def div(P,Q):
    sq=max(Q); M=Q[sq]
    ret={}
    L=P.copy()
    while L:
        e=max(L)
        ee=tuple(a-b for a,b in zip(e,sq))
        assert min(ee)>=0
        h,r=divmod(L[e],M)
        assert r==0
        ret[ee]=h
        L=add(L,scale(mul({ee:1},Q),-h))
    assert mul(ret,Q)==P
    return ret


def evaluate(P,u,z):return sum(c*u**i*z**j for (i,j),c in P.items())


def solve(N1,N2):
    d=N1+N2
    H=factorial(d)*factorial(d+1)
    alpha=add(const(N1),Z1)
    beta=add(const(N2),Z3)
    a=add(const(1),U); b=add(const(2),scale(U,-1))
    ab=mul(a,b); sb=add(a,b); exp=add(alpha,beta)
    seq=[]
    for i in range(min(d,3)+1):
        val={}
        for h in range(i+1):
            denom=factorial(h)*factorial(i-h)*(i+1)
            assert H%denom==0
            val=add(val,scale(times(fall(alpha,i-h),fall(beta,h),power(a,i-h),power(b,h)),H//denom))
        seq.append(val)
    for j in range(3,d):
        guard=scale(times(add(U,const(-1)),add(alpha,scale(beta,-1)),add(exp,const(-j-2))),j-2)
        A=add(mul(alpha,a),mul(beta,b),scale(sb,-j))
        B=mul(add(exp,const(1-j)),ab)
        R=mul(guard,add(scale(mul(A,seq[j]),j+1),scale(mul(B,seq[j-1]),j)))
        lead=scale(guard,(j+1)*(j+2))
        assert lead and evaluate(lead,1,0)==0
        seq.append(div(R,lead))
    for j,V in enumerate(seq):
        for u in (0,1,2):
            for z in (0,1,2):
                ae=N1+z
                be=N2+z**3
                lit=sum(comb(ae,j-h)*comb(be,h)*(1+u)**(j-h)*(2-u)**h
                        for h in range(j+1) if h<=be and j-h<=ae)
                assert evaluate(V,u,z)*(j+1)==H*lit
    return max(d-3,0)


def main():
    checks=sum(solve(a,b) for a in range(7) for b in range(7))
    print(f'{checks} exact nonmonic bivariate divisions across 49 polynomial-valued cases')


if __name__=='__main__':main()
