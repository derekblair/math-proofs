#!/usr/bin/env python3
"""Screen the signed twelve-point bank by its affine two-point cuts."""
from collections import Counter
import sys

assert sys.argv[1] in {"no-circuit","one-circuit"}
C=Counter()
for line in sys.stdin:
    e=list(map(int,line.split()));assert len(e)==8
    X=[0,1,2,4,8,16,32,64,*e[:4]]
    assert len(set(X))==12
    D=[]
    for d in range(1,128):
        w=sum((d&x).bit_count()%2 for x in X)
        if min(w,12-w)<=2:D.append(d)
    group=0 if not D else 1 if len(D)<3 or len(D)==3 and D[0]^D[1]^D[2]==0 else 2
    C[group]+=1
    if group==0 or group==1 and sys.argv[1]=="one-circuit":
        print(line.rstrip())
print(dict(sorted(C.items())),file=sys.stderr)
