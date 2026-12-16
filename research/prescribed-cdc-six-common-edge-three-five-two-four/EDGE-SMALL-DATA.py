#!/usr/bin/env python3
from itertools import permutations
from collections import defaultdict
from pathlib import Path
import sys
M=[[]]+[[(x,y)] for x in range(5) for y in range(5) if abs(x-y)<=1]
M += [[(i,i+1),(i+1,i)] for i in range(4)]
idx={frozenset(x):j for j,x in enumerate(M)}
def trim(rows):
    return frozenset(p for p in rows if not any(p!=q and p[0]<=q[0] and p[1]<=q[1] for q in rows))
def main():
    W=[None,None,defaultdict(lambda:defaultdict(set)),defaultdict(lambda:defaultdict(set)),defaultdict(lambda:defaultdict(set))]
    for s in Path(sys.argv[1]).read_text().splitlines():
        a,b=s.split();a=int(a,16);c=tuple(map(int,b))
        active=[j for j in range(4) if c[1<<j]]
        k=len(active)
        if k not in (2,3,4):continue
        rows=[]
        for z in range(64):
            if a>>z&1:
                p=[z>>(2*i)&3 for i in range(3)];p.append(1^p[0]^p[1]^p[2]);rows.append(p)
        for perm in permutations(active):
            h=sum(1<<u for u in {sum(p[j]<<(2*i) for i,j in enumerate(perm[:-1]))for p in rows})
            assert h
            def pure():
                for i in range(k):
                    for j in range(i+1,k):
                        d=(1<<(2*i)) | ((1<<(2*j)) if j<k-1 else 0)
                        if all((h>>(z^d)&1) and (h>>(z^(2*d))&1) for z in range(1<<(2*k-2)) if h>>z&1):
                            return True
                return False
            if pure():continue
            for m in range(1<<k):
                old=sum(1<<j for i,j in enumerate(perm) if m>>i&1)
                W[k][h][m].add((c[old],c[sum(1<<j for j in active)^old]))
    print('counts',*[len(W[k]) for k in (2,3,4)],file=sys.stderr)
    for k in (2,3,4):
        for f,arr in sorted(W[k].items()):
            print(k,format(f,'x'),*(idx[trim(arr[m])] for m in range(1<<k)))
if __name__=='__main__':main()
