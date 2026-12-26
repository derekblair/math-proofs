#!/usr/bin/env python3
from itertools import combinations

n=24; f=3; a=5; threshold=2*f+a+1
assert threshold==12
def balanced_mass(n,m,d):
    b,r=divmod(n,m)
    return d*b+max(0,r-(m-d))
def partitions(n,m,minval=1):
    if m==0:
        if n==0:yield ()
        return
    for v in range(minval,n//m+1):
        for tail in partitions(n-v,m-1,v):yield (v,)+tail
checks=0
for N in range(1,37):
    for m in range(1,min(N,9)+1):
        P=list(partitions(N,m))
        for d in range(1,m+1):
            assert max(sum(x[:d]) for x in P)==balanced_mass(N,m,d)
            checks+=1
edges=list(combinations(range(6),2))
families=0
for mask in range(1<<len(edges)):
    S=[set(e) for i,e in enumerate(edges) if mask>>i&1]
    if any(not x&y for x,y in combinations(S,2)):continue
    star=not S or bool(set.intersection(*S))
    triangle=len(set().union(*S))<=3
    assert star or triangle
    families+=1
assert [balanced_mass(24,m,m-4+1) for m in (4,5,6)]==[6,9,12]
assert balanced_mass(24,5,2)==9
assert 3*threshold//2+threshold>n
assert 5*threshold>2*n
assert 6*1088+2*32==6592<7*1088
print(f'{families} pairwise-intersecting membership families; {checks} exact balanced-placement limits')
intervals=0
for n in range(6,151):
    for f in range(3,n-2):
        for a in range(n+1):
            B=2*f+a+1
            if not ((f+2)*B>2*n and B<=balanced_mass(n,f+3,3)):continue
            assert all(balanced_mass(n,m,m-f)<B for m in (f+1,f+2))
            assert (f+2)*B>2*n
            if f==3:assert 3*B>n
            else:assert (f-1)*B>n
            intervals+=1
print(f'{intervals} parameter-interval parameter tuples satisfy the proof inequalities')
