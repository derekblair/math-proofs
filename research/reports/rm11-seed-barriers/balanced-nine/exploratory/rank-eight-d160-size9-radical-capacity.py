#!/usr/bin/env python3
"""Upper correlation bound from each proposed radical half and its required XOR."""
from collections import deque
from functools import lru_cache
from math import comb

def chi(x,y):return 1-2*((x&y).bit_count()&1)
def H(a):
    a=list(a)
    for d in (1,2,4,8,16,32,64):
        for x in range(128):
            if not x&d:a[x],a[x|d]=a[x]+a[x|d],a[x]-a[x|d]
    return a
P={12,-4,-20,-36}
def bits(q):
    q=list(q)
    for d in (1,2,4,8,16,32,64):
        for x in range(128):
            if x&d:q[x]^=q[x^d]
    return q
@lru_cache(None)
def distances(sites):
    ans=[255]*256
    ans[0]=0;todo=deque((0,))
    while todo:
        x=todo.popleft()
        for t in sites:
            y=x^(t+128)
            if ans[y]==255:
                ans[y]=ans[x]+1
                todo.append(y)
    return ans
def score(k,a):
    A=H(a)
    xr=0
    for x,v in enumerate(a):
        if v:xr^=x
    Qs=[]
    for b in (0,1):
        d=[b^((xr&y).bit_count()&1) for y in range(128)]
        if any(not any((v:=2*z-6*(k-2*j)) in P or -v in P for j in range(n,k+1,2)) for z,n in zip(A,d)):
            continue
        q=bits(((2*z-6*(k-2*j))&15)==4 for z,j in zip(A,d))
        if any(q[y] for y in range(128) if y.bit_count()>2):
            continue
        B=[sum(q[(1<<i)^(1<<j)]<<j for j in range(7) if i!=j) for i in range(7)]
        if B not in Qs:Qs.append(B)
    hist={}
    for B in Qs:
        for r in range(1,128):
            e=(xr&r).bit_count()&1
            v=sum(((row&r).bit_count()&1)<<i for i,row in enumerate(B))
            # B r + xr (xr·r) equals XOR of the odd-half corrections.
            v^=xr if e else 0
            assert not ((v&r).bit_count()-e)%2
            for side in (0,1):
                rhs=v if side else v^xr
                par=e if side else (k&1)^e
                ordinary=tuple(x for x,t in enumerate(a) if t and ((x&r).bit_count()&1)==side)
                m=distances(ordinary)[rhs+128*par]
                if m>k:continue
                U=64-len(ordinary)-m
                hist[r,side]=max(hist.get((r,side),-128),U)
    return hist
def main():
    for e in (3,15,63):
        for sign in (-1,1):
            v=[0]*128
            for x in (0,1,2,4,8,16,32,64):v[x]=1
            v[e]=sign
            a=[(1-z)%3-1 for z in H(v)];w=sum(bool(x) for x in a)
            for k in range(w&1,16,2):
                B=score(k,a)
                if not B:continue
                U=max(B.values())
                # The pair cap is relative to the 15-flip cone; for
                # 13 and 11 flips each reduction of two raises the
                # required correlation by four.
                c=2*k+2*(w-96)//3
                print(e,sign,w,k,U,c,
                      *(sum(v>=c+4*j for v in B.values()) for j in range(3)),
                      flush=True)
if __name__=='__main__':main()
