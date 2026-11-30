#!/usr/bin/env python3
"""Exact rational signed IV.2 pilot: intensity chords and tilt tangents."""
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, exp, isqrt, log
import sys

H = 1 << 40
START = Q(1,64)
ANCHOR = Q(1,16)
A = [Q(1,169),Q(1,144),Q(1,100),Q(1,64),Q(1,49),Q(1,36),Q(1,25),Q(1,16),Q(1,12),
     Q(1,9),Q(1,6),Q(1,4),Q(3,8),Q(1,2),Q(5,8),Q(3,4),Q(7,8)]
T = [None]*len(A)
for i,(a,b) in enumerate(zip(A,A[1:])):
    m = (a+b)/2
    t = Q(isqrt((m.numerator*(1<<24))//m.denominator),1<<12)
    assert t>0
    for j in (i,i+1):
        y = 1/t-1-(A[j]-t*t)/(2*t**3)
        T[j] = y if T[j] is None else min(y,T[j])
T[-1] = min(T[-1],ANCHOR)
assert all(t > 0 for t in T)

def nth_ceil(mn,md,wn,wd,r,d):
    num = pow(mn,d-r)*pow(wn,r)*pow(H,d)
    den = pow(md,d-r)*pow(wd,r)
    # A guess only. The following exact inequalities certify the result.
    u = min(H,max(1,int(H*exp(((d-r)*(log(mn)-log(md))+r*(log(wn)-log(wd)))/d))+2))
    if u**d*den < num:
        lo,hi=u,H
        assert hi**d*den >= num
        while hi-lo>1:
            j=(lo+hi)//2
            if j**d*den >= num: hi=j
            else: lo=j
        u=hi
    assert u**d*den >= num
    return u


from math import factorial
J=192
out=[]
for i,a in enumerate(A):
    r,d=a.numerator,a.denominator
    u=nth_ceil(1,1,1,64**2*2,r,d)
    c0=0
    for j in range(1,J):
        den=25*j
        M=isqrt((9*H*H)//den)
        if M*M*den < 9*H*H: M+=1
        assert M*M*den >= 9*H*H
        c0+=nth_ceil(M,H,1,64**j*factorial(j),r,d)
        c0+=nth_ceil(M,H,1,64**(j+1)*factorial(j+1),r,d)
    w=nth_ceil(1,1,1,64**J*factorial(J),r,d)
    z=nth_ceil(1,1,1,64*(J+1),r,d)
    assert z<H
    cap=Q(u+c0,H)+Q(2*w,H-z)
    assert cap<=T[i],(i,a,cap,T[i])
    out.append((a,cap,T[i],cap/T[i]))
print(f"q<=1/64; n>=2; {len(A)} tilt nodes; {2*(J-1)*len(A)} interior weight checks")
print("maximum exact guard ratio:",max(out,key=lambda row:row[-1]))
