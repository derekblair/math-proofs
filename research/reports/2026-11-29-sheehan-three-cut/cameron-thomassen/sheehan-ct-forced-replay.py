"""Standalone exact verification of single and joint exposure parity certificates."""
from functools import cache
from itertools import pairwise, permutations
A,B=(0,2,4),(7,9,11)
seeds=[
 (tuple(range(17)),(A,B,(1,5,16,12,6,10,15,8,14,3,13))),
 (tuple(range(17)),(A,B,(1,6,16,14,12,5,10,15,8,3,13))),
 (tuple(range(17)),((0,3,6),(9,11,13,10,14),(1,7,15,4,2,8,16,5,12))),
 (tuple(range(14))+(17,18,14,15,16),(A,B,(3,14,8,15,10,6,17,12,18,16,5,1,13))),
]
def cyc(C):
    return {e(x,y) for x,y in pairwise(C+C[:1])}
def near(C,z):
    j=C.index(z); L=C[j+1:]+C[:j]
    return {e(x,y) for x,y in zip(L[::2],L[1::2])}
def e(x,y):return frozenset((x,y))
def count(V,E,u,v):
    if e(u,v) not in E:return 0
    N={x:{y for y in V if e(x,y) in E} for x in V}
    @cache
    def go(x,W):
        if not W:return int(u in N[x])
        return sum(go(y,W-{y}) for y in W&N[x])
    return go(v,V-{u,v})

def cycles(V,E,u,v):
    if e(u,v) not in E:return []
    N={x:{y for y in V if e(x,y) in E} for x in V}
    def go(L,W):
        if not W:
            if u in N[L[-1]]:yield L
            return
        for y in sorted(W&N[L[-1]]):
            yield from go(L+(y,),W-{y})
    return list(go((u,v),V-{u,v}))

def matched_intervals(R,B):
    G=cyc(B[0])|cyc(B[1])|cyc(B[2])
    def match(V):
        if not V:return True
        x=min(V)
        return any(e(x,y) in G and match(V-{x,y}) for y in V-{x})
    n=len(R)
    return [(u,l) for u in range(n) for l in range(2,n,2)
      if match(frozenset((R+R)[u:u+l]))]

def keycase(R,B):
    u,v,z,y,zp=4,5,7,9,11
    V=frozenset(R)
    D=cyc(R)|near(B[0],u)|near(B[2],v)
    H,Hp=D|near(B[1],z),D|near(B[1],zp)
    K=H|Hp
    delc=cycles(V-{u,v},K,y,z)
    full=cycles(V,K,y,z)
    fs=[cycles(V,S,u,v) for S in (H,Hp)]
    assert all(cyc(L)==cyc(R) for LS in fs for L in LS) and list(map(len,fs))==[1,1]
    assert len(full)==1 and all(e(y,zp) in cyc(L) and e(u,v) in cyc(L) for L in full)
    assert len(delc)%2==1
    return full,delc

def ins(L,w,S):
    i=L.index(w)
    return L[:i]+S+L[i+1:]

def lift(R,B):
    w=14
    T=(w,)+tuple(range(len(R),len(R)+4))
    assert set(R)==set(range(len(R))) and R[(R.index(w)-1)%len(R)] in B[2] and R[(R.index(w)+1)%len(R)] in B[2]
    return ins(R,w,T),B[:2]+(ins(B[2],w,tuple(T[j] for j in (1,3,0,4,2))),)

def check_all(Vorder, B):
    V=frozenset(Vorder); F=cyc(Vorder); col={x:i for i,C in enumerate(B) for x in C}
    assert len(Vorder)==len(V)==len(col) and not F & set().union(*(cyc(C) for C in B))
    fwd=tot=0
    for u,v in pairwise(Vorder+Vorder[:1]):
        a,b=col[u],col[v]
        if a==b:continue
        C=B[3-a-b];G0=F|near(B[a],u)|near(B[b],v)
        for j,z in enumerate(C):
            y,zp=C[(j+1)%len(C)],C[(j+2)%len(C)]
            M,Mp=near(C,z),near(C,zp);H,Hp=G0|M,G0|Mp
            assert Mp-M=={e(y,z)} and M-Mp=={e(y,zp)}
            f,fz=count(V,H,u,v),count(V-{z},H,u,v)
            assert f%2==fz%2==1
            K=H|Hp
            assert all(sum(x in t for t in K)==2 for x in (u,v))
            for t in (z,zp):
                g,gd=count(V,K,y,t),count(V-{u,v},K,y,t)
                assert g%2==gd%2
                fwd+=gd%2
                tot+=1
    return fwd,tot

def verify_block():
    R=set(map(frozenset,pairwise(range(5))))
    for G,p in [({e(3,0),e(4,2)},1),({e(1,3),e(0,4)},2)]:
        for a,b in ((0,4),(0,p),(4,p)):
            choices=[(a,)+L+(b,) for L in permutations(set(range(5))-{a,b})]
            assert sum(all(e(x,y) in R|G for x,y in pairwise(P)) for P in choices)==1

def verify_single():
    R=(0,3,14,11,5,8,13,10,12,1,4,7,9,6,2)
    B=tuple(tuple(range(i,i+5)) for i in (0,5,10))
    u,v,z=3,14,7
    V=frozenset(R); H=cyc(R)|near(B[0],u)|near(B[1],z)|near(B[2],v)
    assert not matched_intervals(R,B)
    avail={f for f in H if z not in f}; required={e(u,v)}
    def force(i):
        inc={f for f in avail if i in f};assert len(inc)==2;required.update(inc)
    def exclude(i):
        inc={f for f in avail if i in f};assert len(required&inc)==2;avail.difference_update(inc-required)
    for i in (3,4,9,14):force(i)
    exclude(0);force(2);exclude(6);force(5)
    bad=(0,3,14,11,5,8,9,6,2,1,4)
    assert set(bad)<V-{z} and cyc(bad)<=required
    assert (count(V,H,u,v),count(V-{z},H,u,v))==(6,0)
    print("one-phase no-interval fixture: full/deleted count (6,0), forced proper cycle",bad)

if __name__=="__main__":
    expected=[(72,72),(36,72),(32,84),(72,72)]
    assert [check_all(*args) for args in seeds]==expected
    print("odd/sampled union counts across all four seeds", expected)
    verify_block()
    for i,dl in [(1,1),(3,3)]:
        R,B=seeds[i]
        for _ in range(3):
            fs,ds=keycase(R,B)
            assert len(fs)==1 and len(ds)==dl
            print("strict union",len(R),(1,1,len(fs),len(ds)))
            R,B=lift(R,B)
    verify_single()

# A prescribed adjacent switch need not work even when the third cycle is a triangle.
R=tuple(range(13))
L=((0,2,4),(1,7,10),(3,5,8,12,6,11,9))
red=cyc(R); V=frozenset(R)
union_green=set().union(*(cyc(C) for C in L))
assert not red & union_green and len(union_green)==13
base=red|near(L[0],4)|near(L[2],5)
T=[]
for y in L[1]:
    i=L[1].index(y); z,zp=L[1][i-1],L[1][(i+1)%3]
    T.append(count(V,base|near(L[1],z)|near(L[1],zp),4,5))
assert T[0]==1 and any(t>1 for t in T[1:])
print("fixed union order-13 barrier (middle 1,7,10):", T)
