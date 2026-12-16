#!/usr/bin/env python3
"""Direct six-load fibre check for selected safe product cutoff instances."""
from collections import defaultdict
from itertools import product
from pathlib import Path
import sys
def payload(f,markers,palette):
    for j in range(64):
        if f>>j&1:
            q=[j>>(2*k)&3 for k in range(3)]
            q.append(1^q[0]^q[1]^q[2])
            z=[0]*6
            for i,c in zip(markers,q):z[i]=palette[c]
            yield z
n=0
for row in Path(sys.argv[1]).read_text().splitlines():
    p,q=[int(x,16) for x in row.split()]
    A=payload(p,[0,1,2,3],[0,2,1,3])
    B=payload(q,[0,1,4,5],[0,3,1,2])
    D=defaultdict(set)
    for x,y in product(A,B):
        z=[a^b for a,b in zip(x,y)]
        D[(z[0]^z[1],*z[2:])].add(z[0])
    assert D and all(len(w)==4 for w in D.values())
    n+=1
print('literal first-orientation pure-fibre checks',n)
