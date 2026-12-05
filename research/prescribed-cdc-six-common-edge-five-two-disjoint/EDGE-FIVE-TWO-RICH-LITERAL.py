#!/usr/bin/env python3
from pathlib import Path
import sys

masks=[[]]+[[(a,b)] for a in range(5) for b in range(5) if abs(a-b)<=1]
masks += [[(a,a+1),(a+1,a)] for a in range(4)]
ids={frozenset(x):i for i,x in enumerate(masks)}
def trans(q):
    p,v=q//16,q%16
    return sum((0,3,1,2)[2*(p>>j&1)+(v>>j&1)]<<(2*(j+1)) for j in range(4))
def twig(f):
    return [(0,2,1,3)[a]+4*(0,2,1,3)[1^a] for a in range(4) if f>>a&1]
def possible(E,z):
    return bool(E[z>>6]>>(z&63)&1)
def target(e,t):
    w=twig(t)
    rows=[0]*4
    for q in range(256):
        if any(possible(e,trans(q)^a) or possible(e,trans(q^(q>>4))^a) for a in w):continue
        rows[q>>6]|=1<<(q&63)
    return rows
def cut_cap(c,t):
    out=[]
    for m in range(16):
        cur=set()
        for p,q in (v[0] for v in masks[1:14]):
            ok=True
            for x in [0,1]:
                u=2*m+x
                if not u:continue
                ok&=any(
                    min(4,p+a,1+q+b)+r>=4 and min(4,q+b,1+p+a)+s>=4
                    for a,b in masks[t[u&3]] for r,s in masks[c[u-1]])
            if ok:cur.add((4-p,4-q))
        out.append(ids[frozenset(x for x in cur if not any(x!=y and x[0]<=y[0] and x[1]<=y[1] for y in cur))])
    return out
n=0
for row in Path(sys.argv[1]).read_text().splitlines():
    e=list(map(lambda x:int(x,16),row.split()))
    assert len(e)==72
    assert target(e[:16],e[47])==e[52:56]
    assert cut_cap(e[16:47],e[48:52])==e[56:]
    n+=1
print('literal five/two inverse masks and cost demand controls',n)
