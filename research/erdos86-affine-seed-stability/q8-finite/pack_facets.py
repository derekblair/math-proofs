#!/usr/bin/env python3
from itertools import combinations
from pathlib import Path
import json, sys

def facet_rows(sources):
    rows=[]
    for s,es in enumerate(sources):
        for i in range(8):
            for k in range(2):
                A=[0]*128
                for a,b in es:
                    d=(a^b).bit_length()-1
                    if d==i or (a>>i&1)!=k:
                        continue
                    x=lambda z:(z&((1<<i)-1))|((z>>(i+1))<<i)
                    A[x(a)]|=1<<(d-(d>i))
                    A[x(b)]|=1<<(d-(d>i))
                rows.append((sum(x.bit_count() for x in A)//2,s,i,k,A))
    return sorted(rows,reverse=True)

def catalogue_rows(canonical):
    # Minamoto packs direction first, smaller vertex second, MSB first.
    E=[(x,x^(1<<i),i) for i in range(7) for x in range(128) if not x>>i&1]
    for j,h in enumerate(canonical):
        a=[0]*128
        v=int(h,16)
        for k,(x,y,i) in enumerate(E):
            if v>>(447-k)&1:
                a[x]|=1<<i
                a[y]|=1<<i
        assert sum(x.bit_count() for x in a)==608
        for i,k in combinations(range(7),2):
            for x in range(128):
                if not (x>>i&1 or x>>k&1):
                    assert not ((a[x]>>i&1) and (a[x]>>k&1)
                         and (a[x^(1<<i)]>>k&1) and (a[x^(1<<k)]>>i&1))
        yield (304,2,j,0,a)

if __name__=='__main__':
    sources=json.loads(Path('sources.json').read_text())
    rows=facet_rows(sources)
    if '--catalogue' in sys.argv:
        rows=list(catalogue_rows(json.loads(Path('orbit-masks.json').read_text())))+rows
    print(len(rows))
    for m,s,i,k,a in rows:
        print(m,s,i,k,*a)
