"""Exact integer Eisenstein ring reference for the edited ternary product."""
from collections import Counter
from itertools import product
from random import Random

Z=(0,0); U=(1,0); W=(0,1); V=(-1,-1)
P=((U,U,U),(U,W,V),(U,V,W),(U,Z,Z))
R=((U,U,U,(-3,0)),(U,V,W,Z),(U,W,V,Z),(Z,Z,Z,(3,0)))

def mul(x,y):
    a,b=x;c,d=y
    return a*c-b*d, a*d+b*c-b*d

def axis_transform(data,matrix,base_in,base_out,d):
    for k in range(d):
        stride=base_in**(d-k-1)
        batch=base_in*stride
        out=[Z]*(base_out**(k+1)*stride)
        for block in range(base_out**k):
            for t in range(stride):
                line=[data[block*batch+j*stride+t]for j in range(base_in)]
                for i,row in enumerate(matrix):
                    vals=[mul(a,b)for a,b in zip(row,line,strict=True)if a!=Z and b!=Z]
                    out[(block*base_out+i)*stride+t]=(sum(x for x,y in vals),sum(y for x,y in vals))
        data=out
    return data

def index(v,b):
    j=0
    for x in v:
        assert 0<=x<b
        j=b*j+x
    return j

def edit(a,b):
    return tuple(3 if x==y==0 else (x+y)%3 for x,y in zip(a,b,strict=True))

def forward(A,d):
    ink=[Z]*(3**d)
    for a in A:
        assert len(a)==d
        ink[index(a,3)]=U
    return axis_transform(ink,P,3,4,d)

def contracted(X,Y,d):
    f=axis_transform([mul(x,y)for x,y in zip(X,Y,strict=True)],R,4,4,d)
    scale=3**d
    assert all(y==0 and x>=0 and x%scale==0 for x,y in f)
    return [x//scale for x,y in f]

def all_counts(A,B,d):
    return contracted(forward(A,d),forward(B,d),d)

def witness(A,B,C,d):
    A=sorted(set(map(tuple,A))); B=sorted(set(map(tuple,B)))
    if not A or not B:
        return None
    Y=forward(B,d)
    counts=contracted(forward(A,d),Y,d)
    target=next((tuple(c) for c in C if counts[index(c,4)]),None)
    if target is None:
        return None
    j=index(target,4)
    while len(A)>1:
        m=len(A)//2
        A=A[:m] if contracted(forward(A[:m],d),Y,d)[j] else A[m:]
    b=tuple((y%3-x)%3 for x,y in zip(A[0],target,strict=True))
    assert b in B and edit(A[0],b)==target
    return A[0],b,target

def tests():
    p=Random(261017420)
    tests=hits=0
    for d in range(0,6):
        for _ in range(55):
            def draw(q,k):
                return [tuple(p.randrange(q) for j in range(d)) for i in range(k)]
            A,B=draw(3,p.randrange(22)),draw(3,p.randrange(22))
            C=draw(4,p.randrange(22))
            if A and B and p.randrange(2):
                C.append(edit(A[0],B[0]))
            oracle=Counter(edit(a,b)for a,b in product(set(A),set(B)))
            exact=all_counts(A,B,d)
            assert sum(exact)==len(set(A))*len(set(B))
            for i,c in enumerate(product(range(4),repeat=d)):
                assert exact[i]==oracle[c]
            got=witness(A,B,C,d)
            assert bool(got)==any(oracle[c]for c in C)
            if got:
                a,b,c=got
                assert a in A and b in B and c in C and edit(a,b)==c
                hits+=1
            tests+=1
    print(tests,"literal all-output and witness cases;",hits,"YES fixtures")
    for d in range(1,7):
        A=list(product(range(3),repeat=d))
        W0=all_counts(A,A,d)
        for i,c in enumerate(product(range(4),repeat=d)):
            expect=1
            for x in c:expect*= (2,3,3,1)[x]
            assert W0[i]==expect
    print("all fibre counts for complete cubes through dimension 6")
    for ell,m in [(2,3),(3,2),(4,2)]:
        d=ell*m
        block=[u for u in product(range(3),repeat=ell) if sum(u)%3==0]
        A=[sum(x,()) for x in product(block,repeat=m)]
        seen=set(A)
        C=[]
        zero=(0,)*ell
        for t in A:
            for k in range(0,d,ell):
                if t[k:k+ell]!=zero:
                    continue
                C.append(t[:k]+(3,)*(ell-1)+t[k+ell-1:])
                break
        assert all(tuple(x%3 for x in c) in seen for c in C)
        assert witness(A,A,C,d) is None
    print("three high-defect, projected-injective NO fixtures")

if __name__=="__main__":
    tests()
