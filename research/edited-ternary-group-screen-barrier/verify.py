#!/usr/bin/env python3
"""Exact controls for positive-safe group screens of edited addition and collinearity."""
from collections import Counter
from itertools import permutations,product,combinations
from math import gcd
from random import Random

GOOD=((0,0,3),(0,1,1),(0,2,2),(1,0,1),(1,1,2),(1,2,0),(2,0,2),(2,1,0),(2,2,1))
BAD=((0,0,0),(1,2,3),(2,1,3))

def cyclic(n):return [[(a+b)%n for b in range(n)]for a in range(n)]
P=list(permutations(range(3)))
S3=[[P.index(tuple(a[b[i]]for i in range(3)))for b in P]for a in P]
def dihedral(n):
    return [[((a//2+(-1)**(a%2)*(b//2))%n)*2+((a+b)%2) for b in range(2*n)]
            for a in range(2*n)]
def mat(name):return {"C2":cyclic(2),"C3":cyclic(3),"C4":cyclic(4),"C5":cyclic(5),
                      "S3":S3,"D4":dihedral(4)}[name]
def truth(a,b):return 3 if a==b==0 else (a+b)%3
def add(a,b):return tuple((x+y)%3 for x,y in zip(a,b))
def edit(a,b):return tuple(truth(x,y) for x,y in zip(a,b))
def proj(c):return tuple(x%3 for x in c)
def sequence(n,d):return list(product(range(n),repeat=d))

def classify_local():
    c={}
    for name in ("C2","C3","C4","C5","S3","D4"):
        G=mat(name);n=len(G)
        verified=set()
        for a,b,c1,d in product(range(n),repeat=4):
            X=[0,a,b];Y=[0,c1,d];H={}
            for i,j,k in GOOD:
                value=G[X[i]][Y[j]]
                if k in H and H[k]!=value:break
                H[k]=value
            else:
                assert H[0]==H[3]==0
                assert X==Y==[0,H[1],H[2]]
                assert all(G[X[i]][X[j]]==X[(i+j)%3]for i in range(3)for j in range(3))
                assert all(G[X[i]][Y[j]]==H[k]for i,j,k in BAD)
                verified.add(a)
        assert verified=={a for a in range(n) if G[G[a][a]][a]==0}
        c[name]=len(verified)
    print("normalized local positive-safe assignments:",c)

def transport_controls():
    rng=Random(554541)
    tests=0
    for d in (1,2,3,4):
        U=sequence(3,d);V=sequence(4,d)
        for _ in range(16):
            s=[rng.randrange(3)for j in range(d)]
            cube=(0,3,4)
            h=lambda x:cube[sum(k*a for k,a in zip(x,s))%3]
            x,y=rng.randrange(6),rng.randrange(6)
            F={a:S3[x][h(a)]for a in U}
            G={b:S3[h(b)][y]for b in U}
            H={c:S3[S3[x][h(proj(c))]][y]for c in V}
            for a in U:
                for b in U:
                    want=S3[F[a]][G[b]]
                    assert want==H[edit(a,b)]
                    z=add(a,b); choices=[[0,3] if u==0 else [u]for u in z]
                    for c in product(*choices):
                        assert want==H[c]
                        tests+=1
    print(f"64 translated nonabelian target screens; {tests} accepted arithmetic checks including aliases")

def finite_countermasks(tbl):
    """All local masks possible while falsifying specified arithmetic defect."""
    n=len(tbl)
    possible=[{0} for _ in BAD]
    def add_downward(out,m):
        if m in out:return
        x=m
        while x:
            out.add(x)
            x=(x-1)&m
    for x1,x2,y1,y2 in product(range(n),repeat=4):
        X=[0,x1,x2];Y=[0,y1,y2]
        a=[[tbl[x][y]for y in Y]for x in X]
        for v0,v1,v2,v3 in product(range(n),repeat=4):
            H=[v0,v1,v2,v3]
            bad=[a[i][j]!=H[k]for i,j,k in BAD]
            if not any(bad):continue
            m=sum(1<<l for l,(i,j,k) in enumerate(GOOD) if a[i][j]==H[k])
            for fail,out in zip(bad,possible):
                if fail:add_downward(out,m)
    return possible

def minima_controls():
    c=[set()for _ in BAD]
    for name in ("C2","C3","C4","C5"):
        P=finite_countermasks(mat(name))
        for k in range(3):c[k]|=P[k]
    abelian=tuple(min(u.bit_count() for u in range(512) if u not in v)for v in c)
    assert abelian==(5,5,5)
    P=finite_countermasks(S3)
    for k in range(3):c[k]|=P[k]
    generic=tuple(min(u.bit_count() for u in range(512) if u not in v)for v in c)
    assert generic==(6,6,6)
    print("minimum positive axioms by defect 000,123,213:",abelian,"abelian;",generic,"all groups")

def groups_of(x,ell):
    return tuple(x[i:i+ell]for i in range(0,len(x),ell))

def dense_controls():
    counts=[]
    for ell,m in ((2,3),(3,2),(4,2)):
        block=[x for x in sequence(3,ell) if sum(x)%3==0]
        U=[sum(seq,())for seq in product(block,repeat=m)]
        n=len(U);Z={}
        for z in U:
            blocks=groups_of(z,ell)
            if (0,)*ell not in blocks:continue
            j=blocks.index((0,)*ell)
            c=z[:ell*j]+(3,)*(ell-1)+z[ell*(j+1)-1:]
            assert proj(c)==z
            Z[z]=c
        assert len(Z)==n-(3**(ell-1)-1)**m
        assert len(set(Z.values()))==len(Z)
        total=0
        for a in U:
            for b in U:
                c=Z.get(add(a,b))
                if c is None:continue
                assert edit(a,b)!=c
                total+=1
        assert total==n*len(Z)
        for S in combinations(range(ell*m),ell-1):
            marginal=Counter(tuple(x[i] for i in S) for x in U)
            assert len(marginal)==3**(ell-1) and len(set(marginal.values()))==1
        counts.append((ell,m,n,len(Z),total))
    print("dense projected-injective NO cases (block length,blocks,n,C,rejected):",counts)

def area(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])

def geometric_controls():
    false=0
    for k in range(2,18):
        A=[(0,2*i)for i in range(k)]+[(1,-1)]
        B=[(2,2*j)for j in range(k)]+[(1,-2)]
        C=[(1,z)for z in range(2*k-1)]
        assert len(set(A+B+C))==len(A)+len(B)+len(C)
        Q={(a,b,c)for a,b,c in product(A,B,C) if area(a,b,c)==0}
        assert len(Q)==k*k+len(C)
        assert all((A[-1],B[-1],c) in Q for c in C)
        rejected=0
        for i,a in enumerate(A[:-1]):
            for j,b in enumerate(B[:-1]):
                assert [c for c in C if (a,b,c)in Q]==[C[i+j]]
                # Transfer via anchor-forced C equality certifies all C.
                rejected+=sum((a,b,c) not in Q for c in C)
        assert rejected==k*k*(2*k-2)
        false+=rejected
    print(f"16 finite planar instances; {false} forced false triples across their ordinary pairs")

if __name__=="__main__":
    classify_local()
    transport_controls()
    minima_controls()
    dense_controls()
    geometric_controls()
