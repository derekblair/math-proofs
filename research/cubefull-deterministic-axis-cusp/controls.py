#!/usr/bin/env python3
"""Exact mechanism and work-envelope controls; Python standard library only."""
from fractions import Fraction as F
from itertools import permutations, product
from math import isqrt, lcm


def gauss(A,C,M,t):
    def point(u):
        a,c=u
        return (M*(F(a,A)-t*F(c,C)),F(c,C))
    def dot(u,v):
        return sum(x*y for x,y in zip(point(u),point(v)))
    x,y=(1,0),(0,1)
    while True:
        if dot(y,y)<dot(x,x):
            x,y=y,x
        n=(dot(x,y)/dot(x,x)+F(1,2)).__floor__()
        if n==0:
            return x,dot(x,x),dot
        y=tuple(b-n*a for a,b in zip(x,y))


def lattice_controls():
    axes=nonaxes=tail=mixed=0
    for A,C,M,t in product((4,8,16,32,64),(4,8,16,32,64),(2,4,8,16,32,64),
                            (F(1,2),F(3,4),F(1),F(5,4),F(3,2),F(7,4))):
        if A<C:
            continue
        (a,c),sq,dot=gauss(A,C,M,t)
        assert sq>0
        # All vectors with length at most our candidate have coordinates in
        # this raw box, by invertibility and bounds on the two transformed axes.
        r=isqrt((sq.numerator+sq.denominator-1)//sq.denominator)+1
        W=(A*(F(1,M)+abs(t))*r).__ceil__()
        V=C*r
        sa,sb,sc=F(M,A),-M*t/C,F(1,C)
        den=lcm(sa.denominator,sb.denominator,sc.denominator)
        sa,sb,sc=map(int,(sa*den,sb*den,sc*den))
        brute=min((sa*i+sb*j)**2+(sc*j)**2 for i in range(-W,W+1)
                   for j in range(-V,V+1) if i or j)
        assert F(brute,den*den)==sq,(A,C,M,t,a,c,sq,brute)
        if a*c==0:
            assert abs(a)+abs(c)==1
            axes+=1
        else:
            nonaxes+=1
            if sq <= F(M,16*A*C):  # reciprocal length >=4 sqrt(AC/M)
                assert abs(F(a*C,c*A)-t) <= F(1,4), (A,C,M,t,a,c,sq)
                tail+=1
        if A>M*C:
            assert c==0, (A,C,M,t,a,c)
            mixed+=1
    return axes,nonaxes,tail,mixed


def cusp_controls():
    checked=0
    for p,q in permutations((3,4,5),2):
        for A,B in product(range(1,7),repeat=2):
            if not (A<p or B<q):
                continue
            ds=[q*i+p*j for i,j in product(range(A+1),range(B+1))]
            for i,j in product(range(A+1),range(B+1)):
                n=min(q*i,p*j)
                assert n<p*q and n*2<=q*A+p*B
                assert ds.count(n)==1
                checked+=1
    return checked


def profiles():
    a,b,u,v=[F(n,10**6) for n in (145187,47294,24295,122347)]
    c,d=(1-3*a-4*b)/5,(1-3*u-4*v)/5
    X=((a,b,c),(u,v,d)); z=tuple(sum(w) for w in zip(*X)); m=sum(z)
    assert all(3*i+4*j+5*k==1 for i,j,k in X)
    ordinary=[sum(row) for row in X]+[z[1]+z[2],(m+2*z[1])/3,(m+2*z[2])/3]
    for i,j in product(range(3),repeat=2):
        U,V=X[0][i],X[1][j]
        ordinary.append(max(m-U-V,min(m-1+(i+2)*U,m-1+(j+2)*V)))
    old,new=[],[]
    for i,j in ((0,1),(0,2),(1,2)):
        p,q=i+3,j+3;l,t=z[i],z[j];f=z[3-i-j];h=F(9,8)*l*t;n=2*(p+q)
        L=max((l-h)/2,X[0][i]-h,X[1][i]-h)
        T=max((t-h)/2,X[0][j]-h,X[1][j]-h)
        ex,ey=(min(F(1,2),F(n-{3:8,4:10,5:8}[k],n)) for k in (q,p))
        old.append(f+h+(p*(1-2*ex)*L+q*(1-2*ey)*T+p*ex*(l-h)+q*ey*(t-h))/n)
        new.append(f+h+(p*(l-h)+q*(t-h))/(2*n))
    assert min(ordinary+old)==F(234187,10**6)>F(117,500)
    assert new[0]==F(25675994568409,112000000000000)<F(1159,5000)
    bal=F(1,6)+F(1,32)+(F(1,6)-F(1,32))/4
    assert F(927,4000)<bal==F(89,384)<F(1159,5000)
    print('old (2,2) exact work exponents:',','.join(str(w) for w in old))
    print('balanced lower-envelope witness:',bal)


if __name__=='__main__':
    profiles()
    counts=lattice_controls()
    print('lattice axis/nonaxis/nonaxis-tail/forced-axis:',counts)
    print('basic cusp contact controls:',cusp_controls())
