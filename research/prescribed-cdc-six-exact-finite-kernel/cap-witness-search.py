#!/usr/bin/env python3
from functools import lru_cache
from collections import deque
from pump_common import F,S,C,combine,update,pure,noK,summary,E,brute

@lru_cache(None)
def pf(P,Q):return combine(P,Q)
@lru_cache(None)
def clean(P):return noK(P)
roots=[(F(i),C(i,1),i) for i in range(3)]
at={(P,c):t for P,c,t in roots}
processed=0
found=None
while processed<len(roots):
    P,c,u=roots[processed];processed+=1
    for Q,e,v in roots[:processed]:
        h=pf(P,Q)
        if not clean(h):continue
        d=update(c,e);key=(h,d)
        if key not in at:
            t=(u,v);at[key]=t;roots.append((h,d,t))
    for i in range(3):
        if len(pf(P,F(i)))!=len(P):continue
        p=update(c,C(i,1))
        if p!=c:
            found=(u,i,c,p,len(P));break
    if found:break
print("three-mark exact first-cap-change search processed / discovered",processed,len(roots))
print("K-free cap-change witness",repr(found))
if found:
    T,i,p,q,n=found
    U=(T,i)
    assert F(T)==F(U) and S(T)==S(U) and noK(F(T)) and noK(F(U))
    assert C(T,1)==p and C(U,1)==q
    print("literal counts",E(T),E(U))
    assert brute(T,1)==p and brute(U,1)==q


    def global_cuts(A,B,masks):
        return tuple(min(4,*(C(A,z)[j]+C(B,z)[j] for j in range(2))) for z in masks)
    R=((2,1),0)
    assert noK(F(R)) and bool(F(T)&F(R))==bool(F(U)&F(R))
    assert global_cuts(T,R,range(1,4))==(3,4,4)
    assert global_cuts(U,R,range(1,4))==(4,4,4)
    print("three-mark matching K-free arms; glued cuts",(3,4,4),(4,4,4))
    Q=(3,(4,5))
    A,B=(T,Q),(U,Q)
    H=(1,(2,(3,(4,5))))
    R=(0,(H,(H,H)))
    assert summary(A)[:2]==summary(B)[:2]
    assert len(F(A))==120 and S(A)==63 and noK(F(A))
    assert F(A)&F(R) and F(B)&F(R)
    assert global_cuts(A,R,range(1,32))==(3,)+(4,)*30
    assert global_cuts(B,R,range(1,32))==(4,)*31
    assert brute(A,1)==C(A,1) and brute(B,1)==C(B,1) and brute(R,1)==C(R,1)
    print("six-mark matching, changed branch K-free 120 loads; sole bad old cut",1)
