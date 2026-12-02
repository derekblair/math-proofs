"""Independent brute-force validation of middle mask filtering and orbits."""
from itertools import permutations, combinations
from pathlib import Path
from audit import RELATIONS, middle_types
from collections import defaultdict

def key(m, perm):
    return frozenset(perm[i] for i in m)

def validate(sh, edges):
    T=middle_types(sh)
    perms=tuple(permutations(range(5)))
    rr=set(edges)
    aut=[p for p in perms if {(p[i],p[j]) for i,j in rr}==rr]
    idx={t:i for i,t in enumerate(T)}
    eligible=[]
    for perm in perms:
        loc={j:i for i,j in enumerate(perm)}
        if any(loc[i]>=loc[j] for i,j in rr):
            continue
        g=[(max(loc[i] for i in d), min(loc[i] for i in u)) for d,u in T]
        incompatible=set()
        for a,b in combinations(range(len(T)),2):
            d,u=T[a]; D,U=T[b]
            if g[a]==g[b] and max(len(u-U)+len(D-d),len(U-u)+len(d-D))<2:
                incompatible.add((1<<a)|(1<<b))
        eligible.append(incompatible)
    passed={m for m in range(1<<len(T))
        if any(all(m&p!=p for p in bad) for bad in eligible)}
    canonical=set()
    for m in passed:
        orbit={sum(1<<idx[(key(d,p),key(u,p))] for i,(d,u) in enumerate(T) if m>>i&1) for p in aut}
        assert orbit<=passed
        canonical.add(min(orbit))
    gen={int(x) for x in Path(sh+'-orbit-masks.txt').read_text().splitlines()}
    assert canonical==gen
    print(sh,'types',len(T),'labeled masks',len(passed),'orbits',len(gen),'max middle',max(map(int.bit_count,gen)))

if __name__=='__main__':
    for sh, edges in RELATIONS.items(): validate(sh,edges)
