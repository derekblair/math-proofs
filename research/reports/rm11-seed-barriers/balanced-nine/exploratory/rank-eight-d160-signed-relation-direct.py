#!/usr/bin/env python3
"""Generate signed affine configurations from relation columns, rather than point subsets."""
from functools import lru_cache
from itertools import combinations_with_replacement
from collections import deque
import sys
def parity(x):return x.bit_count()&1
@lru_cache(None)
def gl(d):
    def go(rows):
        if len(rows)==1<<d:
            yield tuple(rows);return
        S=set(rows)
        for x in range(1<<d):
            if x not in S:yield from go(rows+[y^x for y in rows])
    return list(go([0]))
def normcols(d,m):
    n=1<<d
    gens=[[x^((1<<i) if x>>j&1 else 0) for x in range(n)] for i in range(d) for j in range(d) if i!=j]
    even=[[x for x in range(n) if parity(x&y)] for y in range(1,n)]
    seen=set()
    for extras in combinations_with_replacement(range(n),m-d):
        cnt=[0]*n
        for i in range(d):cnt[1<<i]=1
        for x in extras:cnt[x]+=1
        a=tuple(cnt)
        if a in seen:continue
        if any((s:=sum(cnt[i] for i in q))<4 or s%2 for q in even):
            continue
        orbit={a};todo=deque((a,))
        while todo:
            c=todo.popleft()
            for p in gens:
                b=tuple(c[p[i]] for i in range(n)) # generator involution
                if b not in orbit:orbit.add(b);todo.append(b)
        seen.update(orbit)
        yield a,len(orbit)

def recode(d,c,syn):
    E=[i for i,k in enumerate(c) for _ in range(k)]
    m=len(E);r=m-d-1
    H=[sum((e>>i&1)<<j for j,e in enumerate(E)) for i in range(d)]
    # The all-ones word belongs to the orthogonal complement.
    one=(1<<m)-1
    assert all(not parity(h&one) for h in H)
    row=[one];space={0,one}
    for x in range(1,1<<m):
        if x in space or any(parity(h&x) for h in H):continue
        row.append(x);space|={x^y for y in space}
        if len(row)==r+1:break
    assert len(space)==1<<(r+1)
    pts=[sum((row[i+1]>>j&1)<<i for i in range(r)) for j in range(m)]
    assert len(set(pts))==m
    # Affine basis normalized to 0 and the unit vectors.
    o=pts[0];sel=[0];coord={0:0}
    for j,x in enumerate(pts):
        y=x^o
        if y in coord:continue
        g=1<<(len(sel)-1)
        coord.update({t^y:q^g for t,q in list(coord.items())})
        sel.append(j)
        if len(sel)==r+1:break
    assert len(sel)==r+1 and len(coord)==1<<r
    p=[coord[x^o] for x in pts]
    a=[0]*m
    for i in range(d):
        if syn>>i&1:a[E.index(1<<i)]=1
    assert sum(parity(h&sum(v<<j for j,v in enumerate(a)))<<i for i,h in enumerate(H))==syn
    gs=a[sel[0]]
    v=sum((a[sel[i+1]]^gs)<<i for i in range(r))
    signed=[a[j]^gs^parity(v&p[j]) for j in range(m)]
    assert all(not signed[j] for j in sel)
    order=sorted((p[j],-1 if signed[j] else 1) for j in range(m) if j not in sel)
    assert len(order)==d
    # Confirm every normalized affine relation and the chosen sign syndrome.
    for h in H:
        w=0
        for j,x in enumerate(p):
            if h>>j&1:w^=x|1<<r
        assert w==0
    assert sum(parity(h&sum(v<<j for j,v in enumerate(signed)))<<i for i,h in enumerate(H))==syn
    return tuple(x for x,s in order),tuple(s for x,s in order)
def bank(m,r):
    d=m-r-1
    assert 1<=d<=4
    M=gl(d)
    assert len(M)==(1,1,6,168,20160)[d]
    unsigned=signed=0
    for a,orbit in normcols(d,m):
        unsigned+=1
        stab=[p for p in M if all(a[i]==a[p[i]] for i in range(1<<d))]
        assert orbit*len(stab)==len(M)
        seen=set()
        for b in range(1<<d):
            if b in seen:continue
            seen.update(p[b] for p in stab)
            E,S=recode(d,a,b)
            signed+=1
            yield E,S
    print(f'size={m} rank={r} unsigned={unsigned} signed={signed}',file=sys.stderr)
if __name__=='__main__':
    m,r=map(int,sys.argv[1:])
    for E,S in bank(m,r):print(*E,*S,flush=True)
