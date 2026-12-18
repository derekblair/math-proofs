#!/usr/bin/env python3
"""Exact three-margin certificate and XOR puncture of the 25-site code."""
from pathlib import Path
from runpy import run_path

prev=run_path(str(Path(__file__).with_name('rank-eight-d160-w15-residual-nine-count.py')))
C,dot,V,RR=prev['C'],prev['dot'],prev['T'],prev['R']
# Coefficients on (residual weights 5..8, short weights 1..4,
# original weights 9..12).
F=[
 (-3,-2,1,6,-6,0,-4,6,0,-3,-1,6),
 (2,-3,-2,5,-5,-3,5,-1,0,-1,5,-2),
 (3,-1,-1,3,-1,-1,3,-1,-1,-1,3,-1),
]
for q in range(5,9):
    for j in range(1,5):
        x,y=sorted(min(w,25-w) for w in (q+j,q+9-j))
        if x>=9:
            assert all(f[q-5]+f[j+3]+f[x-1]+f[y-1]>=0 for f in F)

T=[]
for length in (4,6,8):
    S=tuple(sum(C(length,i)*C(9-length,j-i) for i in range(0,length+1,2)) for j in range(1,5))
    assert sum(S)==127
    for v in V:
        for R in RR:
            b=(*R,*S,v[0]-1,*v[1:])
            if all(dot(f,b)>=0 for f in F):
                T.append((length,v,R))
assert len(T)==8
assert {(L,v[0]) for L,v,R in T}=={(8,51),(4,55),(6,55),(8,55),(4,59),(6,59)}
# If the total XOR of the spectral support were itself a site, after
# puncturing it, the length-24 code would have all weights even.
# Odd smaller sides lose this site and even ones do not.
assert all(64*v[0]+16*(v[1]+v[2])==6080 for _,v,_ in T)
assert 256*24-24**2==5568
# At 51 directions only relation length 8 is allowed. Any line of
# short directions partitions the sites as 1,8,8,8, and its three
# 8-circuits all have zero XOR. Thus this case forces the forbidden
# total XOR to be its singleton site.
U=[(L,v,R) for L,v,R in T if v[0]!=51]
assert len(U)==6 and min(v[0] for _,v,_ in U)==55
assert 55-C(15,2)//2==3
print("42 combinations -> 8 by integer inequalities -> 6 after XOR puncture")
print("at least 55 nine-site directions; at least three with at most one collapsed pair")
