#!/usr/bin/env python3
"""Integer-only residual certificate for at least 51 nine-site directions."""
from math import comb
from pathlib import Path
from runpy import run_path

def C(n,k):
    return comb(n,k) if 0<=k<=n else 0
def K(n,j,a):
    return sum((-1)**x*C(a,x)*C(n-a,j-x) for x in range(j+1))
def outer():
    L=[]
    for a in range(256):
        for b in range(256-a):
            left=255-a-b
            c,r=divmod(5775-49*a-25*b-left,8)
            if r or not 0<=c<=left:
                continue
            v=(a,b,c,left-c)
            if all((u:=K(25,j,0)+K(25,j,25)+sum(2*x*K(25,j,t) for x,t in zip(v,(9,10,11,12))))>=0 and u%512==0 for j in range(0,26,2)):
                L.append(v)
    return L
def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

res=run_path(str(Path(__file__).with_name('rank-eight-d162-w8-residual-exact.py')))['res']
J,R=res(16,5)
assert J==[5,6,7,8]
assert R==[(0,112,0,15),(20,56,44,7),(24,48,40,15)]
# First shelf has minimum distance six. Puncture the support of a
# minimum word: the dimension-7 length-10 residual has distance at
# least three, violating radius-one sphere packing.
assert (1<<7)*(1+10)>1<<10
R=R[1:]
a=(-1,2,-1,2)
b=(2,-1,-1,2)
for q in J:
    for j in range(10):
        x,y=sorted(min(w,25-w) for w in (q+j,q+9-j))
        if x>=9:
            assert a[q-5]+b[x-9]+b[y-9]>=0
L=max(dot(a,r) for r in R)
V=outer()
assert L==62 and len(V)==11 and all(v[0]>0 for v in V)
T=[v for v in V if L+dot(b,v)-b[0]>=0]
assert len(T)==7 and min(v[0] for v in T)==51
assert 51-comb(15,2)//3==16
print(f"residual score {L}; outer shelves {len(V)} -> {len(T)}; min nine-site directions 51; at least 16 have at most two pairs")
