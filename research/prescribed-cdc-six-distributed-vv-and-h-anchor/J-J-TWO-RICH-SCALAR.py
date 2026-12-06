#!/usr/bin/env python3
"""Exact all-depth two-labelled projections for 2-rich vs 2 arbitrary J ends."""
from functools import lru_cache
from itertools import product

L=(0,2,1,3);R=(0,3,1,2);T=(0,1,3,2)
W=[(j&3,j>>2) for j in range(16)]
def point(f):
    return [W[i] for i in range(16) if f>>i&1]
def pack(a,b,p=(0,1,2,3)):
    return p[a]+4*p[b]
@lru_cache(None)
def fold(f,g):
    X=0
    for (u,v),(x,y) in product(point(f),point(g)):
        a=L[u]^R[x];b=L[v]^R[y]
        X|=(1<<pack(a,b))|(1<<pack(a,b,T))
    return X
def closer():
    s={(2,1),(16,2),(1,4)};previous=-1
    while len(s)>previous:
        previous=len(s)
        s|={(fold(f,g),m|n) for (f,m),(g,n) in product(s,repeat=2)}
    return s
def form(a,d):
    return (a>>1) if d==1 else (a&1 if d==2 else (a^a>>1)&1)
def directions(t):
    return (1,) if t==0 else (2,3)
def blocks(u,v,a,b):
    anchor_a=2*a if u==0 else a
    anchor_b=2*b if v==0 else b
    Q=set()
    for da,db in product(directions(u),directions(v)):
        x,y=R[db],L[da]
        if x==y:continue
        r,s=R[anchor_b],L[anchor_a]
        Q.add((x,y,form(r,x),form(s,y)))
        Q.add((T[x],T[y],form(T[r],T[x]),form(T[s],T[y])))
    return Q
def main():
    states=closer()
    by={i:sorted(f for f,s in states if s==i) for i in range(8)}
    print('reachable exact support sizes',[len(by[i])for i in range(1,8)])
    reg=[(0,1),(1,0),(0,2),(2,0),(1,2),(2,1),(2,3)]
    sigs=[(u,v,a,b,blocks(u,v,a,b))for u,v,a,b in product(range(2),repeat=4)]
    for i,j in reg:
        A=by[7^(1<<i) if i<2 else 7];B=by[7^(1<<j) if j<2 else 7]
        n=0;fai=set();w=None
        for f,g in product(A,B):
            q=point(fold(f,g))
            for u,v,a,b,S in sigs:
                if not any(form(x,d)==c and form(y,e)==h for x,y in q for d,e,c,h in S):
                    n+=1;fai.add((u,v));w=(f,g,u,v,a,b)
        print(i,j,'full tested',len(A)*len(B)*16,'block misses',n,'types',sorted(fai),'example',w)
if __name__=='__main__':main()
