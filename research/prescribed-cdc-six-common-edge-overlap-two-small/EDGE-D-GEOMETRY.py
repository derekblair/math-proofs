#!/usr/bin/env python3
"""Independent profile of role orbits by 3-by-3 label category matrices."""
from itertools import combinations,product
from pathlib import Path
import re,sys
def cat(pair,i):
    a,b=(p>>i&1 for p in pair)
    return 2 if a and b else 0 if a else 1
def sig(A,B):
    x=[[0]*3 for _ in range(3)]
    for i in range(6):x[cat(A,i)][cat(B,i)]+=1
    perm=[[0,1,2],[1,0,2]]
    r=perm if A[0].bit_count()==A[1].bit_count() else perm[:1]
    return min(tuple(x[i][j] for i in I for j in J)for I,J in product(r,perm))
D=[(a,b) for a,b in combinations([i for i in range(1,64) if i.bit_count()==4],2)if a|b==63]
A=[(3,60),(7,56),(7,57),(15,51)]
n=[]
for i,f in enumerate(sys.argv[1:]):
    raw=Path(f).read_text()
    got=[(int(p),int(q)) for p,q in re.findall(rf'^PAIR {i} (\d+) (\d+) lower ',raw,re.M)]
    gotS=[sig(A[i],b) for b in got]
    assert len(set(gotS))==len(gotS)
    assert set(gotS)=={sig(A[i],b) for b in D}
    n.append(len(gotS))
assert n==[4,3,8,8]
print('exact disjoint role signature cover',n)
