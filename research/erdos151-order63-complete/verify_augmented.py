#!/usr/bin/env python3
"""Independent exact link filters and compatibility replay on an unlabeled census."""
import sys
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path

def bitindices(mask):
    while mask:
        lsb = mask & -mask
        yield lsb.bit_length()-1
        mask ^= lsb

def parse(line):
    n = line[0]-63
    w=[0]*n
    for k,(i,j) in enumerate((i,j) for j in range(n) for i in range(j)):
        if (line[k//6+1]-63) & 1<<(5-k%6):
            w[i] ^= 1<<j
            w[j] ^= 1<<i
    return w

by_order = Counter()
after_local = Counter()
positive = Counter()
balanced = []
for line in Path(sys.argv[1]).read_bytes().splitlines():
    w=parse(line); n=len(w)
    d=tuple(r.bit_count() for r in w)
    assert all(2<=x<=4 for x in d)
    assert not any(w[x]&w[y] for x in range(n) for y in bitindices(w[x]))
    by_order[n]+=1
    # Generate ambient-forced nonedge masks, then list independent triple
    # and quadruple witnesses directly via successive mask intersections.
    safe=[sum(1<<y for y in range(n) if y!=x and not(w[x]>>y&1)
              and (max(d[x],d[y])==4 or w[x]&w[y])) for x in range(n)]
    forbidden=False
    for a in range(n):
        for b in bitindices(safe[a]>>(a+1)<<(a+1)):
            J=safe[a]&safe[b]
            J=J>>(b+1)<<(b+1)
            for c in bitindices(J):
                if sum(d[x]==4 for x in (a,b,c))>=2:
                    forbidden=True
                Z=(J&safe[c])>>(c+1)<<(c+1)
                for e in bitindices(Z):
                    vals=sorted((d[a],d[b],d[c],d[e]))
                    if vals[-1]+vals[-2]>=7:
                        forbidden=True
    if forbidden: continue
    after_local[n]+=1
    low=sum(1<<i for i in range(n) if d[i]==2)
    roots=[i for i in range(n) if d[i]==4]
    deficit=low.bit_count()-len(roots)
    rich=sum((w[x]&low).bit_count()>=3 for x in roots)
    if deficit<0: positive[(n,deficit,low.bit_count(),len(roots))]+=1
    if n>=9 and rich: assert deficit>rich
    if deficit==0:
        for h in roots:
            rays=list(bitindices(w[h]))
            sig=tuple(d[i] for i in rays)
            overlaps=tuple((i,j) for i,j in combinations(range(4),2)
                           if (w[rays[i]]&w[rays[j]]) & ~(1<<h))
            balanced.append((line,sig,overlaps,low,w))
assert by_order=={8:71,9:305,10:1853}
assert after_local=={8:44,9:122,10:392}
assert positive=={(9,-1,0,1):2} and len(balanced)==10
assert all(set(x[1])<={2,3} for x in balanced)

surviving_graphs=set()
total=0
pairs=set()
for a,(g,c,P,L,w) in enumerate(balanced):
    for b,(h,d,Q,M,v) in enumerate(balanced):
        for order in permutations(range(4)):
            inv={p:i for i,p in enumerate(order)}
            # Forbid both directions by looking only at overlapping pairs.
            if any(d[order[i]]==3==d[order[j]] for i,j in P):continue
            if any(c[inv[i]]==3==c[inv[j]] for i,j in Q):continue
            assert g==h and len(w)==len(v)==8
            assert sum(c[i]==2==d[order[i]] for i in range(4))==1
            li=list(bitindices(L));ri=list(bitindices(M))
            assert len(li)==len(ri)==2
            assert not (w[li[0]]>>li[1]&1) and not(v[ri[0]]>>ri[1]&1)
            surviving_graphs.add(g)
            pairs.add((a,b))
            total+=1
assert len(surviving_graphs)==1 and len(pairs)==4 and total==64
print("Generated",sorted(by_order.items()),"admissible",sorted(after_local.items()))
print("Positive links by (order, deficit, low, high)",sorted(positive.items()))
print("Balanced marked objects",len(balanced),"ordered matchings",len(balanced)**2*24)
print("Four ordered pairs; 64 surviving bijections of canonical link",next(iter(surviving_graphs)))
