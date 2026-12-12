#!/usr/bin/env python3
"""Check exact matching in every refined root small color option fixture directly."""
from pathlib import Path
import sys

def load(f,palette=0):
    d={(0,1,2,3),(0,2,1,3)}
    pi=(0,2,1,3) if palette else (0,1,2,3)
    for i,k in enumerate(f):
        while k:
            x=k&-k;z=64*i+x.bit_length()-1;k^=x
            p,v=divmod(z,16)
            raw=[2*(p>>j&1)+(v>>j&1) for j in range(4)]
            raw.append(1^raw[0]^raw[1]^raw[2]^raw[3])
            yield tuple(pi[x]for x in raw)

def audit(line):
    x=list(map(lambda t:int(t,16),line.split()))
    A=list(load(x[:4]));B={w for w in load(x[4:8],1)}
    mode=x[8]
    for a in A:
        for k in range(64):
            if not mode>>k&1 or a[4]!=k&3: continue
            l0,l1,t=k&3,k>>2&3,k>>4
            u=3^l0^l1^t
            if (a[0],a[1],a[2]^t,a[3]^u,l1) in B:
                return
    raise AssertionError(line)
if __name__=='__main__':
    lines=Path(sys.argv[1]).read_text().splitlines()
    for row in lines:audit(row)
    assert lines
    print('PASS independent literal physical-color matches in all',len(lines),'exact root pair/small-profile rows')
