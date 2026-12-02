#!/usr/bin/env python3
from fractions import Fraction as Q
T=((Q(1,3),Q(-1)),(Q(-1),Q(1,3)),(Q(4,3),Q(4,3)))
h=Q(1,4)
def area(P):
    return abs(sum(a*d-b*c for (a,b),(c,d) in zip(P,P[1:]+P[:1])))/2
def clip(P,m,n,t):
    E=[]
    f=lambda x: m*x[0]+n*x[1]-t
    for a,b in zip(P,P[1:]+P[:1]):
        fa,fb=f(a),f(b)
        if fa<=0:E.append(a)
        if (fa<0<fb) or (fb<0<fa):
            s=fa/(fa-fb)
            E.append((a[0]+s*(b[0]-a[0]),a[1]+s*(b[1]-a[1])))
    return tuple(E)
base=area(T)
def cdf(w,t):return area(clip(T,*w,t))/base
def average(w):
    # The swept cap area is a quadratic on this entire interval;
    # there is no intermediate vertex of its line projection.
    v={sum(m*i for m,i in zip(w,a)) for a in T}
    assert all(not -h<t<h for t in v)
    return (cdf(w,-h)+4*cdf(w,0)+cdf(w,h))/6
p=average((1,0));q=cdf((0,1),0);s=average((1,1))
assert (p,q,s)==(Q(21,64),Q(9,28),Q(573,1600))
assert max(p,q)<Q(1,3)<s<Q(1,2)
for a,b in T:
    for k in [-h,h]:
        z=Q(1,2)+a/8;y=z+b/32;x=z-a/32+k/32
        assert all(0<t<1 for t in (x,y,z))
        assert Q(3,4)*z+Q(1,8)-Q(1,128)<=x<=Q(3,4)*z+Q(1,8)+Q(1,128)
        assert y>=Q(3,4)*z+Q(5,48) and y>=Q(19,12)*z-Q(25,72)
        assert y<=Q(31,28)*z-Q(5,168)
print(p,q,s,'exact inverse-comparison probabilities')
