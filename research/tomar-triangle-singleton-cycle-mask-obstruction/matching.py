#!/usr/bin/env python3
from itertools import combinations, permutations
from collections import Counter
import json,sys
V=tuple(range(8))
def match(xs):
    if not xs:
        yield ()
        return
    x,*ys=xs
    for y in ys:
        for t in match(tuple(z for z in ys if z!=y)):
            yield ((x,y),)+t
mode=sys.argv[1]
if mode=='recursive':
    M=list(match(V))
elif mode=='permutation':
    M=sorted({tuple(sorted(tuple(sorted(p[i:i+2])) for i in range(0,8,2))) for p in permutations(V)})
else:
    raise ValueError(mode)
assert len(M)==len(set(M))==105
E={m:set(m) for m in M}
base=((0,1),(2,3),(4,5),(6,7))
def connected(a,b):
    if mode=='recursive':
        u=[[] for _ in V]
        for i,j in a+b:u[i].append(j);u[j].append(i)
        assert all(len(xs)==2 for xs in u)
        todo=[0];seen={0}
        for i in todo:
            for j in u[i]:
                if j not in seen:seen.add(j);todo.append(j)
        assert len(seen) in (4,8)
        return len(seen)==8
    x={i:j for u,v in a for i,j in [(u,v),(v,u)]}
    y={i:j for u,v in b for i,j in [(u,v),(v,u)]}
    assert x[0]!=y[0]
    i=y[x[0]]; steps=1
    while i!=0:
        i=y[x[i]]; steps+=1
        assert steps<=4
    assert steps in (2,4)
    return steps==4
live=[x for x in M if not (E[x]&E[base])]
pairs={(a,b):connected(a,b) for a in [base,*live] for b in live if not E[a]&E[b]}
# Remaining 3 matchings are ordered by singleton color. Their arc incidence is unlabeled.
P=Counter()
for a in live:
    for b in live:
        if (a,b) not in pairs:continue
        for c in live:
            if (a,c) not in pairs or (b,c) not in pairs:continue
            seq=(base,a,b,c)
            P[sum(int(pairs[x,y])<<i for i,(x,y) in enumerate(combinations(seq,2)))]+=1
missing=sorted(set(range(64))-P.keys())
def deg(mask):
    D=[0]*4
    for i,(x,y) in enumerate(combinations(range(4),2)):
        if mask>>i&1:D[x]+=1;D[y]+=1
    return tuple(sorted(D))
bad={(0,0,1,1),(1,1,1,1),(0,2,2,2),(1,1,2,2)}
assert set(missing)=={m for m in range(64) if deg(m) in bad}
assert len(P)==39 and sum(P.values())==27456 and len(missing)==25
print(json.dumps({'matchings':len(M),'orderedTriples':sum(P.values()),'allowedMasks':dict(sorted(P.items())),'forbidden':missing},sort_keys=True))
