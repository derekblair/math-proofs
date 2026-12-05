#!/usr/bin/env python3
"""Rank-four signed hull templates by unsigned affine orbits and all sign gauges."""
from collections import deque
from itertools import combinations,product
import sys

def bank(s):
    assert 9<=s<=12
    r=4;n=1<<r
    G=[tuple(x^(1<<i) for x in range(n)) for i in range(r)]
    G += [tuple(x^(((x>>i)&1)<<j) for x in range(n)) for i in range(r) for j in range(r) if i!=j]
    allMasks={sum(1<<i for i in S) for S in combinations(range(n),s)}
    todo=set(allMasks)
    count=0
    while todo:
        seed=min(todo);todo.remove(seed);Q=deque([seed]);count+=1
        while Q:
            e=Q.popleft();xs=[i for i in range(n) if (e>>i)&1]
            for f in G:
                u=sum(1<<f[x] for x in xs)
                if u in todo:todo.remove(u);Q.append(u)
        pts=[i for i in range(n) if (seed>>i)&1]
        orig=pts[0];coord={0:0}
        for x in pts[1:]:
            u=x^orig
            if u not in coord:
                bit=len(coord)
                coord.update({v^u:c^bit for v,c in list(coord.items())})
        assert len(coord)==n
        ext=sorted(coord[x^orig] for x in pts if coord[x^orig] not in [0,1,2,4,8])
        assert len(ext)==s-5
        for sig in product((-1,1),repeat=s-5):print(*ext,*sig)
    print(f'size={s}, rank=4, unsigned={count}, sign-gauged={count*(1<<(s-5))}',file=sys.stderr)

if __name__=='__main__':bank(int(sys.argv[1]))
