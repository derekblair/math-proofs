#!/usr/bin/env python3
from collections import Counter
from itertools import product
from pathlib import Path
from EDGE_MONO_CONTROL import unpack, literal_graft
import sys

def main():
    code=[[]]+[[(i,j)] for i in range(5) for j in range(5) if abs(i-j)<=1]
    code += [[(i,i+1),(i+1,i)] for i in range(4)]
    def lookup(x,m):
        if m<16:return code[x[m]]
        return [(b,a) for a,b in code[x[31^m]]]
    def graft(rows,mark_in):
        u,v=(1,0) if mark_in else (0,1)
        return [(min(4,a+u,1+b+v),min(4,b+v,1+a+u)) for a,b in rows]
    ctr=Counter()
    for row in Path(sys.argv[1]).read_text().splitlines():
        t=row.split();m=int(t[40]);assert 1<=m<=31 and len(t)==41
        A=unpack(t);B=unpack(t[4:])
        assert not (literal_graft(A,True)&literal_graft(B,False))
        left=graft(lookup([int(v,16) for v in t[8:24]],m&15),bool(m&16))
        right=graft(lookup([int(v,16) for v in t[24:40]],m),False)
        assert not any(a+c>=4 and b+d>=4 for (a,b),(c,d) in product(left,right))
        ctr[m]+=1
    assert sum(ctr.values())==27
    print('27 exact colour failures checked in full coordinates; all have a literal failed cut')
    print('failed cut mask histogram:',sorted(ctr.items()))
if __name__=='__main__':main()
