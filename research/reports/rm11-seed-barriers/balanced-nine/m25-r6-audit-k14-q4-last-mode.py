"""Pointwise exact energy-minus-alignment contradiction for z=61,h=0,p=14,a=4."""
from collections import Counter
from pathlib import Path
from sys import argv

A=list(map(int,Path(argv[1]).read_text().split()[65:]))+[0]*64
assert len(A)==128
P={6,-2,-10,-18}
def sign(v):
    return int(v in P)-int(-v in P)
C=Counter()
for y in range(128):
    z=y^61
    if y>=z:continue
    a,b=A[y],A[z]
    vals=[]
    for c in range(-14,15,2):
        s=sign(a-3*c)
        if s and s==sign(b-3*c):
            vals.append(c*c-4*s*c)
    assert vals
    C[(a,b,min(vals))]+=1
assert sum(C.values())==64
low=sum(k[2]*n for k,n in C.items())
target=64*14-4*8*14
assert low==512 and target==448 and low>target
for (a,b,c),n in sorted(C.items()):print(a,b,c,n)
print(f'k=14 q=4 p=14 a=4 z=61 h=0: pointwise lower bound {low}; required {target}; impossible')
