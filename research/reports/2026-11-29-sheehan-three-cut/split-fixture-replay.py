"""Literal checks for the degree-four splitting and exposure parity examples."""
from itertools import combinations
from collections import Counter

C=([0,2,6],[1,8,4],[3,5,7])
RED=tuple(range(9))
V=set(RED)
def e(x,y):return tuple(sorted((x,y)))
def cyc(P):return {e(x,y) for x,y in zip(P,P[1:]+P[:1])}
def near(c,z):
    j=c.index(z); return {e(c[(j+1)%3],c[(j+2)%3])}
def paths(V,E,s,t):
    def go(P,W):
        if not W:
            if P[-1]==t:yield P
            return
        if P[-1]==t:return
        for z in W:
            if e(P[-1],z) in E:yield from go(P+[z],W-{z})
    return go([s],set(V)-{s})
def cycles(V,E,t):
    a,b=t
    return _cycles(V,E,a,b)
def _cycles(V,E,a,b):
    assert e(a,b) in E
    return [cyc([a]+P) for z in V-{a,b} if e(z,a) in E for P in paths(V-{a},E,b,z)]

def table():
    R=cyc(RED)
    B=set().union(*(cyc(c) for c in C))
    assert not R & B
    fixed=[]
    grid={}
    who={v:i for i,c in enumerate(C) for v in c}
    for i,j in zip(RED,RED[1:]+RED[:1]):
        a,b=who[i],who[j]
        if a==b:continue
        k=3-a-b
        M=near(C[a],i)|near(C[b],j)
        grid[e(i,j)]={z:len(cycles(V,R|M|near(C[k],z),(i,j))) for z in C[k]}
    assert list(grid[(0,1)].values())==[1,3,1]
    assert [gd[5] for ed,gd in grid.items() if set(ed) <= set(C[0]) | set(C[1])]==[3,3,3]
    assert sum(map(lambda d:sum(d.values()),grid.values()))%2==1
    assert any(h%2==0 for d in grid.values() for h in d.values())

    # Suppress red 0--1, carrying its forced context as the labeled edge 2--8.
    U=set(range(2,9));red=cyc(tuple(sorted(U)));protected=(2,8)
    M=near(C[0],0)|near(C[1],1)|near(C[2],3)|near(C[2],7)
    E=red|M; y=5
    P=(((4,6),(3,7)),((4,3),(6,7)),((4,7),(6,3)))
    H=Counter()
    for c in cycles(U,E,protected):
        k=tuple(sorted(z for a,b in c for z in ([b] if a==y else [a] if b==y else [])))
        assert len(k)==2
        H[k]+=1
    D=U-{y}; F=[]
    for (a,b),(c,d) in P:
        mid=tuple(sorted(D-{a,b,c,d}));q=0
        for s in range(1<<len(mid)):
            X={a,b}|{z for i,z in enumerate(mid) if s>>i&1}
            for A in paths(X,E,a,b):
                E1={e(x,z) for x,z in zip(A,A[1:])}
                for B in paths(D-X,E,c,d):
                    E2={e(x,z) for x,z in zip(B,B[1:])}
                    q+=protected in E1|E2
        F.append(q)
    assert F==[0,2,0] and H[(3,7)]==1
    for q,((a,b),(c,d)) in enumerate(P):
        side={a,b};other={c,d}
        assert (sum(H[e(x,z)] for x in side for z in other)+sum(v for i,v in enumerate(F) if i!=q))%2==0
    print('fixed crossing',list(grid[(0,1)].values()),'all crossing total',sum(sum(x.values()) for x in grid.values()))
    print('figure-eight counts',F,'two green edges used',H[(3,7)],'three split identities verified')
if __name__=='__main__':table()
