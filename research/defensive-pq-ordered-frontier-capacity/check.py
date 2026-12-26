from functools import cache
from itertools import product
from math import comb

@cache
def M(A,B,D):
    if D==0 or B==1:return 1
    return max(sum(M(A,B-i,D-1) for i in range(k))
               for k in range(2,min(A,B)+1))

def formula(A,B,D):
    C=[1]+[0]*(B-1)
    for _ in range(D):
        C=[sum(C[max(0,j-A+1):j+1]) for j in range(B)]
    return sum(C)

@cache
def explicit_trees(A,D):
    T=[()]
    if D:
        for k in range(2,A+1):
            T.extend(product(explicit_trees(A,D-1),repeat=k))
    return tuple(T)

def measure(T):
    q=[T];peak=1;leaves=0
    while q:
        x,*q=q
        if x:q=list(x)+q
        else:leaves+=1
        peak=max(peak,len(q))
    return leaves,peak

grid=0
for A,B,D in product(range(2,7),range(1,15),range(0,22)):
    val=M(A,B,D); assert val==formula(A,B,D)
    if A==2:assert val==sum(comb(D,j) for j in range(min(D,B-1)+1))
    if A>=B:assert val==comb(D+B-1,B-1)
    grid+=1
literal=0
for A,D in [(2,d) for d in range(5)]+[(3,d) for d in range(4)]:
    states=[measure(t) for t in explicit_trees(A,D)]
    for B in range(1,A*D+2):
        assert max(k for k,b in states if b<=B)==M(A,B,D)
    literal+=len(states)
assert M(2,4,32)==5489 and 2272*5489==12_471_008
print(f'PASS: {grid} polynomial/recurrence cases, {literal} literal ordered trees, exact example')
