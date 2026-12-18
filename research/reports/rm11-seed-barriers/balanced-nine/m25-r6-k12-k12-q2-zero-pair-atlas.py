"""Enumerate signed zero pairs modulo signed-base linear maps and sheet shears."""
from collections import Counter, deque
from itertools import combinations, product
from pathlib import Path
from sys import argv,stderr
_,*vals=Path(argv[1]).read_text().split()
F=list(map(int,vals[:64]))*2
G=[list(map(int,l.split())) for l in Path(argv[2]).read_text().splitlines()]
assert len(G)==144 and all(sorted(g)==list(range(64)) and all(F[x]==F[g[x]] for x in range(64)) for g in G)
Z=[x for x,f in enumerate(F) if f==0]
P={tuple(zip(xs,sg)) for xs in combinations(Z,2) for sg in product((-1,1),repeat=2)}
assert len(P)==4140
def move(pair,f):
    return tuple(sorted((f(x),s) for x,s in pair))
maps=[lambda x,g=g:(g[x&63]|(x&64)) for g in G]
maps += [lambda x,b=1<<i:x^(64*(((x|64)&b).bit_count()%2)) for i in range(7)]
used=set(); chart=[]
while P-used:
    seed=min(P-used)
    orbit={seed};q=deque([seed])
    while q:
        cur=q.popleft()
        for f in maps:
            out=move(cur,f)
            if out not in orbit:
                orbit.add(out);q.append(out)
    assert min(orbit)==seed and orbit<=P and not (used&orbit)
    # Independent one-step expansion over all maps composed with all 128 shears.
    expansion=set()
    for g in G:
        pair=move(seed,lambda x:g[x&63]|(x&64))
        for a in range(128):
            expansion.add(move(pair,lambda x:x^(64*(((x|64)&a).bit_count()%2))))
    assert expansion==orbit
    used |= orbit;chart.append((seed,len(orbit)))
for i,(pair,n) in enumerate(chart):
    print(i,*pair[0],*pair[1],n)
print(f'raw {len(P)} orbits {len(chart)} sizes {sorted(Counter(n for _,n in chart).items())}',file=stderr)
