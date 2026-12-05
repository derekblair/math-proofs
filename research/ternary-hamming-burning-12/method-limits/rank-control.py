from fractions import Fraction as F
from itertools import combinations
from collections import Counter

def rank(A):
    A = [list(map(F,a)) for a in A]
    i = 0
    for j in range(4):
        k = next((k for k in range(i,len(A)) if A[k][j]), None)
        if k is None:continue
        A[k],A[i]=A[i],A[k]
        v=A[i][j]
        A[i]=[a/v for a in A[i]]
        for k in range(i+1,len(A)):
            v=A[k][j]
            A[k]=[x-v*y for x,y in zip(A[k],A[i])]
        i+=1
    return i

pairs=list(combinations(range(4),2))
cn=Counter()
for mask in range(1,64):
    E=[{*ab} for i,ab in enumerate(pairs) if mask>>i&1]
    R=[]
    for e in E:
        a,b=sorted(set(range(4))-e)
        R.extend([[int(i in e)-int(i==b) for i in range(4)],
                  [int(i==a)-int(i==b) for i in range(4)]])
    star=bool(set.intersection(*E))
    d=rank(R)
    assert (d<4)==star
    assert d==(2 if len(E)==1 else 3 if star else 4)
    cn['star' if star else 'nonstar',d]+=1
for key in sorted(cn):
    print(key,cn[key])
