#!/usr/bin/env python3
"""All role orientations and literal affine-rich endpoint anchors in J/J."""
from functools import lru_cache
from itertools import product

TAU=(0,1,3,2)
L=(0,2,1,3)
R=(0,3,1,2)
RICH=("V","H")
ALL=range(6)
REPS=((0,1),(1,0),(0,2),(2,0),(1,2),(2,1),(2,3))

@lru_cache(None)
def unrecoded(missing, kind, a):
    v=[i for i in ALL if i!=missing]
    out=set()
    for b in range(16):
        high,low=(a,b) if kind=="V" else (b,a)
        high|=(high.bit_count()&1)<<4
        low|=(1^(low.bit_count()&1))<<4
        data=[0]*6
        for k,j in enumerate(v):
            data[j]=2*(high>>k&1)+(low>>k&1)
        out.add(tuple(data))
        if kind=="H":
            out.add(tuple(TAU[x] for x in data))
    return out

def enc(d,p):
    return sum(p[x]<<(2*j) for j,x in enumerate(d[:5]))

@lru_cache(None)
def recoded(missing,kind,a,position):
    return [enc(d,L if position==0 else R) for d in unrecoded(missing,kind,a)]

FLIP=[enc([(u>>(2*j))&3 for j in range(5)],TAU) for u in range(1024)]

def endpoint(i,j):
    out=[]
    for ik,jk,a,b in product(RICH,RICH,range(16),range(16)):
        f=0
        for x,y in product(recoded(i,ik,a,0),recoded(j,jk,b,1)):
            q=x^y
            f|=(1<<q)|(1<<FLIP[q])
        out.append(f)
    return out

def main():
    left=endpoint(0,1)
    total=0
    for i,j in REPS:
        right=endpoint(i,j)
        for p,q in product(left,right):
            assert p&q,(i,j)
            total+=1
        print(i,j,'literal exact pairs',len(left)*len(right))
    print('PASS total',total)

if __name__=='__main__':main()
