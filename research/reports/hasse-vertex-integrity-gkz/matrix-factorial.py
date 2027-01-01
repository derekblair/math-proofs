#!/usr/bin/env python3
"""Baby-step/giant-step products over Z/q using only monic division."""
from math import comb, isqrt
import random


def trim(A):
    while A and not A[-1]:A.pop()
    return A


def sub(A,B,q):
    return trim([((A[i] if i<len(A) else 0)-(B[i] if i<len(B) else 0))%q
                 for i in range(max(len(A),len(B)))])


def add(A,B,q):
    return trim([((A[i] if i<len(A) else 0)+(B[i] if i<len(B) else 0))%q
                 for i in range(max(len(A),len(B)))])


def mul(A,B,q):
    if not A or not B:return []
    size=len(A)+len(B)-1
    w=max(1,( (min(len(A),len(B))*(q-1)**2).bit_length()+7)//8)
    def pack(A):
        return int.from_bytes(b''.join((x%q).to_bytes(w,"little") for x in A),"little")
    v=(pack(A)*pack(B)).to_bytes(w*size,"little")
    return trim([int.from_bytes(v[i:i+w],"little")%q for i in range(0,len(v),w)])


def inv_unit(A,n,q):
    assert A[0]==1
    b=[1];w=1
    while w<n:
        w=min(n,2*w)
        b=mul(b,sub([2%q],mul(A[:w],b,q)[:w],q),q)[:w]
    return b


def rem(A,B,q):
    assert B[-1]==1
    if len(A)<len(B):return A
    k=len(A)-len(B)+1
    C=mul(A[::-1][:k],inv_unit(B[::-1],k,q),q)[:k]
    C=(C+[0]*(k-len(C)))[::-1]
    return sub(A,mul(B,C,q),q)


def product_tree(xs,q):
    tree=[([(-x)%q,1],None,None) for x in xs]
    while len(tree)>1:
        nxt=[]
        for i in range(0,len(tree),2):
            a=tree[i]
            if i+1==len(tree):nxt.append(a)
            else:
                b=tree[i+1]
                nxt.append((mul(a[0],b[0],q),a,b))
        tree=nxt
    return tree[0]


def multipoint(A,tree,q):
    B,left,right=tree
    a=rem(A,B,q)
    if left is None:return [a[0] if a else 0]
    return multipoint(a,left,q)+multipoint(a,right,q)


def shift(P,b,q):
    return trim([sum(P[j]*comb(j,i)*pow(b,j-i,q) for j in range(i,len(P)))%q
                 for i in range(len(P))])


def horner(P,x,q):
    v=0
    for a in reversed(P):v=(v*x+a)%q
    return v


def pmat(A,B,q):
    n=len(A)
    C=[[[] for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for k in range(n):
            for j in range(n):
                C[i][j]=add(C[i][j],mul(A[i][k],B[k][j],q),q)
    return C


def mat(A,B,q):
    return [[sum(x*y for x,y in zip(a,b))%q for b in zip(*B)] for a in A]


def identity(n):
    return [[int(i==j) for j in range(n)] for i in range(n)]


def block(M,b,q):
    level=[[[shift(P,i,q) for P in row] for row in M] for i in range(b)]
    while len(level)>1:
        level=[pmat(level[i+1],level[i],q) if i+1<len(level) else level[i]
               for i in range(0,len(level),2)]
    return level[0]


def accelerated(M,start,length,q):
    n=len(M)
    if not length:return identity(n)
    b=isqrt(length)
    k=length//b
    B=block(M,b,q)
    T=product_tree([start+i*b for i in range(k)],q)
    values=[[multipoint(P,T,q) for P in row] for row in B]
    C=identity(n)
    for t in range(k):
        C=mat([[a[t] for a in row] for row in values],C,q)
    for x in range(start+k*b,start+length):
        C=mat([[horner(P,x,q) for P in row] for row in M],C,q)
    return C


def direct(M,start,length,q):
    C=identity(len(M))
    for i in range(start,start+length):
        C=mat([[horner(P,i,q) for P in row] for row in M],C,q)
    return C


def replay():
    rng=random.Random(29894)
    tests=0
    for q in (4,9,25,49,101,343):
        for n in (1,2,3):
            for _ in range(11):
                M=[[[rng.randrange(q) for _ in range(rng.randrange(1,5))]
                    for j in range(n)] for i in range(n)]
                L=rng.randrange(160);s=rng.randrange(20)
                assert accelerated(M,s,L,q)==direct(M,s,L,q)
                tests+=1
    for p in (101,997,1009):
        assert accelerated([[[0,1]]],1,p-1,p)==[[p-1]]
        assert accelerated([[[1,1]]],0,p-1,p**2)==direct([[[1,1]]],0,p-1,p**2)
    print(tests,"ordered matrix products over residue rings; 6 factorial-scale tests")

if __name__=="__main__":
    replay()
