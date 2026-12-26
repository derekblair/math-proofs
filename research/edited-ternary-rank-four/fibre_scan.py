"""Deterministic reference and literal tests for the weighted fibre scan."""
from bisect import bisect_left
from itertools import groupby, product
from math import prod
from random import Random

ALLOWED=((1,2),(0,1,2),(0,1,2),(0,))
FIBRES=(2,3,3,1)

def edit(a,b):
    return tuple(3 if x==y==0 else (x+y)%3 for x,y in zip(a,b,strict=True))

def unique(rows):
    return [row for row,_ in groupby(sorted(map(tuple,rows)))]

def contains(rows,x):
    i=bisect_left(rows,x)
    return i<len(rows) and rows[i]==x

def scan(A,B,C):
    A,B,C=map(unique,(A,B,C))
    if not A or not B or not C:
        return None,0
    tested=0
    for c in C:
        z=tuple(u%3 for u in c)
        sides=tuple(ALLOWED[u] for u in c)
        W=prod(FIBRES[u] for u in c)
        # In the scan of a real input list, reject the incompatible
        # coordinates before the lookup. In the mixed-radix scan they
        # are built into the iterator and no incompatible a is generated.
        swapped=len(B)<len(A)
        L,R=(B,A) if swapped else (A,B)
        rows=L if len(L)<W else product(*sides)
        generated=len(L)>=W
        for a in rows:
            tested+=1
            if generated:
                if not contains(L,a):
                    continue
            elif any(x not in options for x,options in zip(a,sides,strict=True)):
                continue
            b=tuple((u-x)%3 for x,u in zip(a,z,strict=True))
            if contains(R,b):
                return (b,a,c) if swapped else (a,b,c),tested
    return None,tested

def literal(A,B,C):
    C=set(C)
    return any(edit(a,b) in C for a,b in product(A,B))

def function_controls():
    rng=Random(261017420)
    tests=0;no=0;yes=0
    for d in range(0,10):
        for _ in range(220):
            def draw(q):
                return [tuple(rng.randrange(q) for _ in range(d))for i in range(rng.randrange(21))]
            A,B,C=draw(3),draw(3),draw(4)
            if A and B and rng.randrange(3)==0:
                C.append(edit(A[0],B[0]))
            answer,k=scan(A,B,C)
            assert bool(answer)==literal(A,B,C)
            if answer:
                a,b,c=answer
                assert a in A and b in B and c in C and edit(a,b)==c
                yes+=1
            else:
                assert k==sum(min(len(set(A)),len(set(B)),prod(FIBRES[u] for u in c))
                             for c in set(C))
                no+=1
            tests+=1
    print(tests,"literal decision controls;",yes,"YES;",no,"NO")

def moments():
    for d in range(0,9):
        w=[prod(FIBRES[u] for u in c) for c in product(range(4),repeat=d)]
        for q in range(1,7):
            total=sum(wi**q for wi in w)
            assert total==(2*3**q+2**q+1)**d
    print("54 exact fibre moment identities")

def dense_no():
    for ell,m in [(2,3),(3,2),(4,2)]:
        zero=(0,)*ell
        blocks=[v for v in product(range(3),repeat=ell) if sum(v)%3==0]
        U=[sum(a,())for a in product(blocks,repeat=m)]
        C=[]
        for x in U:
            bins=[x[i:i+ell]for i in range(0,len(x),ell)]
            if zero in bins:
                j=bins.index(zero)
                C.append(x[:j*ell]+(3,)*(ell-1)+x[(j+1)*ell-1:])
        answer,k=scan(U,U,C)
        assert answer is None
        exact_rejected=len(U)*len(C)
        assert k<=exact_rejected
        if ell>=4:
            assert k<exact_rejected
        assert sum(prod(FIBRES[u] for u in c) for c in C)>=k
        print(f"NO fixture n={len(U)}: {k} local candidates versus {exact_rejected} projected arithmetic hits")

if __name__=="__main__":
    function_controls()
    moments()
    dense_no()
