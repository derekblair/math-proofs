"""Exact rank-eight dense algorithm for the L5 loop of Majdoddin 20.14(c)."""
from collections import Counter
from itertools import product
from random import Random

L=tuple(tuple(int(x) for x in row) for row in ("01234","10342","24013","32401","43120"))
pi=(0,4,2,3,1)
BASE=tuple(tuple(pi[(i+pi[j])%5] for j in range(5))for i in range(5))
Z=(0,0,0,0)
def integer(n):return (n,0,0,0)
def zeta(k):
    k%=5
    return (-1,-1,-1,-1) if k==4 else tuple(int(i==k)for i in range(4))
def mul(a,b):
    H=[0]*5
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            H[(i+j)%5]+=x*y
    return tuple(H[i]-H[4]for i in range(4))
def sum_ring(terms):
    out=[0]*4
    for a in terms:
        for k,x in enumerate(a):out[k]+=x
    return tuple(out)
def diff(i,j):
    return tuple(integer(int(a==i)-int(a==j))for a in range(5))
MA=tuple(tuple(zeta(k*i)for i in range(5))for k in range(5))+(diff(1,4),diff(1,3),diff(2,3))
MB=tuple(tuple(zeta(k*pi[j])for j in range(5))for k in range(5))+(diff(0,2),diff(2,3),diff(2,3))
RO=tuple(tuple(zeta(-k*pi[c])for k in range(5))+
         (integer(5*(int(c==1)-int(c==4))),)*2+(integer(5*(int(c==0)-int(c==1))),)
         for c in range(5))
def index(w):
    i=0
    for c in w:
        assert 0<=c<5
        i=5*i+c
    return i
def transform(A,M,d):
    bo,bi=len(M),len(M[0])
    for p in range(d):
        stride=bi**(d-p-1); outer=bo**p
        B=[Z]*(outer*bo*stride)
        for i in range(outer):
            for j in range(stride):
                v=[A[(i*bi+k)*stride+j]for k in range(bi)]
                for h,row in enumerate(M):
                    B[(i*bo+h)*stride+j]=sum_ring(mul(x,y)for x,y in zip(v,row)if x!=Z and y!=Z)
        A=B
    return A
def forward(A,M,d):
    x=[Z]*(5**d)
    for a in A:x[index(a)]=integer(1)
    return transform(x,M,d)
def counts(A,B,d):
    a,b=forward(A,MA,d),forward(B,MB,d)
    v=transform([mul(x,y)for x,y in zip(a,b)],RO,d)
    assert all(x[1:]==(0,0,0) and x[0]>=0 and x[0]%5**d==0 for x in v)
    return [x[0]//5**d for x in v]
def edit(a,b):
    return tuple(L[i][j]for i,j in zip(a,b,strict=True))
def witness(A,B,C,d):
    A=sorted(set(A)); B=sorted(set(B))
    if not A or not B:return None
    ans=counts(A,B,d)
    c=next((x for x in C if ans[index(x)]),None)
    if c is None:return None
    ix=index(c)
    while len(A)>1:
        h=len(A)//2
        A=A[:h] if counts(A[:h],B,d)[ix] else A[h:]
    b=tuple(L[i].index(j)for i,j in zip(A[0],c,strict=True))
    assert b in B and edit(A[0],b)==c
    return A[0],b,c
def main():
    rng=Random(1724)
    assert all(sorted(r)==list(range(5))for r in L)
    assert all(sorted(L[i][j]for i in range(5))==list(range(5))for j in range(5))
    for i,j in product(range(5),repeat=2):
        q=[int(k==L[i][j]) for k in range(5)]
        assert counts([(i,)],[(j,)],1)==q
    test=0;yes=0
    for d in range(5):
        for _ in range(24):
            def draw(m):return [tuple(rng.randrange(5)for k in range(d)) for i in range(m)]
            A,B,C=draw(rng.randrange(16)),draw(rng.randrange(16)),draw(rng.randrange(16))
            if A and B and rng.randrange(3)==0:C.append(edit(A[0],B[0]))
            old=Counter(edit(a,b)for a,b in product(set(A),set(B)))
            actual=counts(A,B,d)
            assert actual==[old[c]for c in product(range(5),repeat=d)]
            out=witness(A,B,C,d)
            assert bool(out)==any(old[x]for x in C)
            if out:yes+=1
            test+=1
    for d in (1,2,3,4):
        A=list(product(range(5),repeat=d))
        assert counts(A,A,d)==[5**d]*(5**d)
    print("25 local products;",test,"exact all-output/witness controls;",yes,"YES; four complete cubes")
if __name__=="__main__":
    main()
