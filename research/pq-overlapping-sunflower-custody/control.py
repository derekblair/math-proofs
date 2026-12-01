from itertools import combinations
from collections import Counter

# Columns: two shared masks, two petal-1 masks, two petal-2 masks, key.
A=[
[1,0,0,0,0,0,0],
[0,1,0,0,0,0,0],
[160,217,26,230,0,0,156],
[85,134,62,1,0,0,55],
[187,160,108,171,0,0,17],
[25,81,146,25,0,0,95],
[113,53,239,79,0,0,45],
[102,202,0,0,51,77,93],
[48,46,0,0,78,143,215],
[236,254,0,0,151,1,139],
[85,30,0,0,145,35,118],
[249,24,0,0,22,4,35],
]
def mul(a,b):
    r=0
    while b:
        if b&1: r ^= a
        b>>=1
        a=(a<<1)^((a>>7)*0x11b)
    return r
T=[[mul(a,b) for b in range(256)] for a in range(256)]
inv=[0]+[r.index(1) for r in T[1:]]
def rank(I,m):
    basis={}
    for u in I:
        v=A[u][:m]
        for i in range(m):
            if v[i]==0: continue
            if i not in basis:
                basis[i]=[T[inv[v[i]]][x] for x in v]
                break
            v=[x^T[v[i]][y] for x,y in zip(v,basis[i])]
    return len(basis)

# Independent structural-rank control by exact maximum matching in
# the indicated row-to-column support graph, not the closed formula.
support=[{j for j,x in enumerate(row) if x} for row in A]
actual=[{0},{1}]+[{0,1,2,3,6}]*5+[{0,1,4,5,6}]*5
assert support==actual
def matching(I,m):
    owner={}
    def grow(i,seen):
        for j in support[i]:
            if j>=m or j in seen: continue
            seen.add(j)
            if j not in owner or grow(owner[j],seen):
                owner[j]=i
                return True
        return False
    for i in I: grow(i,set())
    return len(owner)

U=set(range(12))
G=[set(range(7)),{0,1,7,8,9,10,11}]
private=set()
hist=Counter()
for mask in range(1<<12):
    I=frozenset(i for i in U if mask>>i&1)
    z=len(I&{0,1})
    a=len(I&{2,3,4,5,6})
    b=len(I&{7,8,9,10,11})
    p=max(0,a-2)+max(0,b-2)
    base=z+min(a,2)+min(b,2)
    for j in (6,7):
        assert rank(I,j)==matching(I,j)==base+min(j-4-z,p)
    leakage=rank(I,7)-rank(I,6); hist[leakage]+=1
    if leakage==0: private.add(I)
assert sorted(hist.items())==[(0,2244),(1,1852)]

cnt=0
necessary=set()
for R in G:
    for I in combinations(sorted(R),5):
        assert rank(I,7)==5
        for i in I:
            assert frozenset(I)-{i} in private
            necessary.add(i)
        cnt+=1
assert necessary==U

receipts=Counter()
for mask in range(1<<12):
    D=frozenset(i for i in U if mask>>i&1)
    W=U-D
    if W in private and all(W|{j} in private for j in D):
        receipts[len(D)]+=1
assert min(receipts)==7 and receipts[7]==400
print('all literal privacy views',len(private),'leaking views',hist[1])
print('rank-matching instances',2*(1<<12),'local recovery sets',cnt)
print('workers with one-symbol converse',len(necessary))
print('minimum receipts in complete mask-rank policy',min(receipts),'minimal receipts',receipts[7])
