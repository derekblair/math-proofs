#!/usr/bin/env python3
"""Feed exact Q(sqrt(-5)) ideal factorizations through the denominator/ramification charts."""
from itertools import product
from math import gcd,lcm
from sympy import factorint
import imaginary_quadratic_local_control as QC
import imaginary_quadratic_ideal_control as IC
def iv(a):
    assert all(x==int(x)for x in a)
    return tuple(map(int,a))
def run():
    checked=nonprincipal=lifted=high=0
    inputs=[]
    for t,D,k in product(range(1,68),range(1,37),[2,3,4]):
        if min(factorint(t*t+5*D*D).values())>=k:inputs.append((t,D,k))
    for exp in [2,4,8,16,32,64]:
        t,d=map(abs,IC.power((2,1),exp))
        inputs.append((t,d,2))
    for t,D,k in inputs:
        g=gcd(t,D); w=(t//g,D//g);d=w[1]
        B,alphas,kap,kk=IC.R(w,d,g,k)
        M=5*lcm(*(x.denominator for x in kap))
        for e,z in alphas.items():
            R=kap
            for j,b in alphas.items():
                if j!=e:R=IC.mul(R,IC.power(b,j))
            K=iv(IC.scale(R,2*M));Z=iv(IC.scale(z,2));C=2**(e+1)*M
            assert IC.mul(K,IC.power(Z,e))==IC.scale(w,C)
            for p in [2,5]:
                if d%p:continue
                a=IC.val(d,p);ell=IC.val(C,p)
                s=IC.val(gcd(*Z),p)
                assert s*e<=ell
                V=tuple(x//p**s for x in Z)
                assert IC.mul(K,IC.power(V,e))==IC.scale(w,C//p**(s*e))
                L=ell-s*e;n=IC.val(IC.N(V),p)
                assert IC.val(IC.N(K),p)+e*n==2*L
                v=IC.val(e,p)+L-n
                h=a+L;H=max(n+1,v+1,L+1)+v
                chart=0 if V[1]%p else 1
                X,Y=V if chart==0 else V[::-1]
                neighbors=QC.locally(5,K,e,p,a,L)
                assert any(c==chart and (X-r*Y)%m==0 for c,r,m in neighbors),(w,B,e,p,K,Z,n,L)
                checked+=1
                nonprincipal+=any(b==IC.P for b in B.values())
                lifted+=h>H
                high+=a>=4
    print(checked,'integrated class/projective rows;',nonprincipal,'nonprincipal tuple classes;',lifted,'actual high-precision lifts;',high,'ordinate valuations >=4')
if __name__=='__main__':run()
