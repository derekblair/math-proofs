#!/usr/bin/env python3
"""Exact, standard-library checks of the toric Taylor-column weight gain."""
from fractions import Fraction as F
from heapq import heappop, heappush
from itertools import product
from math import comb


def exact_margin():
    h,x,b=F(311,10000),F(3,32),F(249,1000)
    a=7*h+(F(1,2)-12*h)*x
    assert 0<x<a<b and b*b < 2*h
    bound=b-b**3/(6*h)+x*(b-a)**2/(2*h)
    assert bound==F(10626095343,63692800000)
    margin=bound-(F(1,6)+F(1,10000))
    assert margin==F(12778189,191078400000)>0
    print('integral lower bound',bound,'strict margin',margin)


def kernel():
    # s^j t^i(s^q t^p-1)^k; check all e-orders < k after
    # t=s^(-q/p)+e. Euler derivatives in s multiplied by p^u.
    count=0
    for p,q in [(3,4),(3,5),(4,5)]:
        for i,j,k in product(range(3),range(3),range(1,6)):
            for u,v in product(range(7),range(k)):
                z=0
                for l in range(k+1):
                    exponent=p*(j+q*l)-q*(i+p*l-v)
                    z+=(-1)**(k-l)*comb(k,l)*comb(i+p*l,v)*exponent**u
                assert z==0,(p,q,i,j,k,u,v)
                count+=1
    return count


def packing_literal(T):
    r=(T+1)**2
    k=(3*T)//32
    cap=r-max(0,T-3*k+1)*max(0,T-4*k+1)
    def literal(limit):
        heap=[(0,0,0)]
        used=low=cost=0
        while used<r:
            w,u,v=heappop(heap)
            heappush(heap,(w+311,u+1,v))
            if u==0:
                heappush(heap,(w+10000,0,v+1))
            if v<k:
                if low==limit:
                    continue
                low+=1
            cost+=w
            used+=1
        return F(cost,10000)
    return literal(r),literal(cap)


def lattice_prefix(weight, lo=0, hi=None):
    count=cost=0
    stop=weight//10000+1
    if hi is not None:
        stop=min(stop,hi)
    for v in range(lo,stop):
        n=(weight-10000*v)//311+1
        count+=n
        cost+=n*10000*v+311*n*(n-1)//2
    return count,cost


def threshold(required, count_and_sum):
    lo,hi=-1,1
    while count_and_sum(hi)[0]<required:
        hi*=2
    while hi>lo+1:
        m=(hi+lo)//2
        if count_and_sum(m)[0]>=required:
            hi=m
        else:
            lo=m
    n,s=count_and_sum(hi)
    return s-(n-required)*hi


def packing(T):
    r=(T+1)**2
    k=(3*T)//32
    cap=r-max(0,T-3*k+1)*max(0,T-4*k+1)
    free=threshold(r,lattice_prefix)
    low=lambda w:lattice_prefix(w, hi=k)
    low_cap=threshold(cap,low)
    def capped(w):
        n,s=low(w)
        if n>cap:
            n,s=cap,low_cap
        m,t=lattice_prefix(w,lo=k)
        return n+m,s+t
    cost=threshold(r,capped)
    assert cost>=free
    if T<=64:
        assert packing_literal(T)==(F(free,10000),F(cost,10000))
    return F(free,10000),F(cost,10000),r*T*(F(1,6)+F(1,10000))

def menu():
    entries=[(F(619,20000),10000,F(1,4000),F(589685525549,60000)),
             (F(31,1000),4096,F(1,2500),F(4005185329,7500)),
             (F(311,10000),4096,F(1,1250),F(55398606839,15000)),
             (F(623,20000),4096,F(1,1000),F(15806754799,3000))]
    for h,T,extra,receipt in entries:
        r=(T+1)**2
        k=3*T//32
        cap=r-max(0,T-3*k+1)*max(0,T-4*k+1)
        step,den=h.numerator,h.denominator
        def prefix(weight, lo=0, hi=None):
            stop=weight//den+1
            if hi is not None:
                stop=min(stop,hi)
            n=s=0
            for v in range(lo,stop):
                z=(weight-den*v)//step+1
                n+=z
                s+=z*den*v+step*z*(z-1)//2
            return n,s
        low=lambda w:prefix(w,hi=k)
        lowest=threshold(cap,low)
        def capped(w):
            n,s=low(w)
            if n>cap:
                n,s=cap,lowest
            m,t=prefix(w,lo=k)
            return n+m,s+t
        gain=F(threshold(r,capped),den)-r*T*(F(1,6)+extra/2)
        assert gain==receipt>0,(h,gain)
        print('menu h',h,'T',T,'extra',extra,'strict gain',gain)


if __name__=='__main__':
    exact_margin()
    print('literal kernel derivative checks',kernel())
    witnessed=0
    for T in [16,32,64,128,256,512,1024,2048,4096]:
        un,cap,raw=packing(T)
        if un < raw < cap:
            witnessed+=1
        print('T',T,'unrestricted-raw',un-raw,'capped-raw',cap-raw)
    assert witnessed>0
    menu()
