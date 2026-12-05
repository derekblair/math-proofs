import random
from itertools import product
import os
from affine_strip import *
rng=random.Random(4789458)
def random_boxes():
    count=0
    for n in (2,3,4,5):
        for _ in range(35):
            pivot=[rng.randrange(-4,5) for i in range(n)]
            A=[[F(320+17*i if i==j and i<n-1 else F(rng.randrange(-4,5),4)) for j in range(n)] for i in range(n)]
            A[-1][-1]=F(3,4)
            if n>2:
                A[0][n-1]=F(0)
                A[n-1][0]=F(1,4)
            point=[F(x) for x in pivot]
            point[-1]+=F(rng.randrange(9),9)
            off=[dot(row,point) for row in A]
            try: ans=translate_compress(A,off)
            except ValueError: print(n,A,off);raise
            for v in product(*(range(x-2,x+3) for x in pivot)):
                if all(abs(dot(row,v)-pad)<=1 for row,pad in zip(A,off)):
                    assert ans is not None and dot(ans[0],v)==ans[1]
            count+=1
    return count
def planted():
    used=hits=checked=0
    for e in (3,4,5):
        for n in ((22,27,30,35) if os.getenv("FULL") else (22,35)):
            F0=1<<n
            for i in range(6 if os.getenv("FULL") else 2):
                C=rng.randrange(1,65)
                h=rng.randrange(0,3 if i%2 else 1)
                u0=F0+rng.randrange(0,3000)
                W=u0+h
                # M positive, planted hit well beyond the threshold: chosen half sqrt.
                t=isqrt(C*W**e)//2+rng.randrange(-100,101)
                M=C*W**e-t*t
                alo,ahi=0,W
                while ahi-alo>1:
                    k=(alo+ahi)//2
                    if C*k**e>=M: ahi=k
                    else: alo=k
                v0=u0-ahi
                if not v0 or not M>0: continue
                V=1<<(v0.bit_length()-1)
                H=3 if i%2 else 1
                for D,Sd in ((1,1),(2,1),(2,2),(3,2)):
                    rows,shift=strip(C,M,e,t%C,V,u0,ahi+2*V,H,D,Sd)
                    # Each planted lifted integer vector is really contained.
                    z=t//C
                    w=[h**k for k in range(1,D+1)]+[h**j*z for j in range(Sd)]
                    assert all(abs(dot(row,w)-b)<=1 for row,b in zip(rows,shift))
                    result,lower=solve_block(C,M,e,t%C,u0,H,D,Sd,rows,shift)
                    expect=[]
                    for ht in range(H):
                        n=C*(u0+ht)**e-M;zt=isqrt(n)
                        if zt*zt==n and zt%C==t%C:expect.append((u0+ht,zt))
                    assert result==expect and (W,t) in result
                    used+=lower;hits+=len(result);checked+=1
    assert used
    return checked,used,hits
print("translated synthetic boxes",random_boxes(),flush=True)
print("planted row blocks (total, certificate used, exact hits)",*planted(),flush=True)


def full_rows():
    checked=0
    for C in (1,3,12):
        for e in (3,4,5):
            for M in (1,4,12,63,200):
                for r in range(C):
                    Z=[(u,t) for u in range(1,46) if (n:=C*u**e-M)>0 and (t:=isqrt(n))**2==n and t%C==r]
                    assert Z==solve_row(C,M,e,r,1,45,2,2)
                    checked+=1
    return checked
print("exact whole-row controls",full_rows(),flush=True)
