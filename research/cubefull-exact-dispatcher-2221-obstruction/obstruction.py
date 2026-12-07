#!/usr/bin/env python3
"""Exact arithmetic obstruction for the unchanged .2221 both-top dispatcher."""
from fractions import Fraction as Q
from itertools import product

a,b,c = Q(535,3072),Q(679,4096),Q(417,2560)
h = {(3,4):Q(9,8)*a*b,(3,5):Q(9,8)*a*c,(4,5):Q(9,8)*b*c}
m=a+b+c
intercept=b+h[3,5]+(3*(a-Q(1,3)-h[3,5])-5*h[3,5])/33
t=(m-a+Q(1,3)-intercept)/(4+Q(14,33))
r=m-a+Q(1,3)-4*t
assert (t,r)==(Q(336699427,3061841920),Q(510095767,2296381440))
assert r > Q(2221,10000)
x=(a-Q(1,3)+3*t,b-t,c-t,Q(1,3)-3*t,t,t)
assert all(0<z<1 for z in x)
assert sum(x[j]*(3+j) for j in range(3))==1
assert sum(x[j+3]*(3+j) for j in range(3))==1
assert (x[0]+x[3], x[1]+x[4],x[2]+x[5])==(a,b,c)
assert x[0]>max(x[1:3]) and x[4]==x[5]>x[3]
base=[sum(x[:3]),sum(x[3:]),b+c,(m+2*b)/3,(m+2*c)/3]
assert min(base)>r
assert all(m-x[i]-x[j+3]>=r for i,j in product(range(3),repeat=2))
assert min(m-x[i]-x[j+3] for i,j in product(range(3),repeat=2))==r
for p,q,held in [(3,4,c),(3,5,b)]:
    eta=h[p,q]
    assert x[p-3]-x[p]>eta and x[q]-x[q-3]>eta
    rate=held+eta+(p*(x[p-3]-eta)+q*(x[q]-eta))/(2*p*q+p)
    assert rate>=r
    if q==5: assert rate==r
    print((p,q),"selected high nonminimal",rate)
eta=h[4,5]
fallback=a+eta+(4*(b-eta)+5*(c-eta))/68
assert fallback>r
print((4,5),"selected low fallback",fallback)
print("strict obstruction for 0.2221",r)
print("t",t)
