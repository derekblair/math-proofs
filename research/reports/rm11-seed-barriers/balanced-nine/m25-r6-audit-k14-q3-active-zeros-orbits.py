"""Enumerate and quotient all signed pairs of centered-zero active sites."""
from pathlib import Path
from itertools import combinations, product
from sys import argv
base,group,out=map(Path,argv[1:])
F=list(map(int,base.read_text().split()[1:65]))
G=[tuple(map(int,l.split())) for l in group.read_text().splitlines()]
assert len(G)==144 and len(set(G))==144
for g in G:
    assert len(g)==64 and set(g)==set(range(64)) and g[0]==0 and g[60]==60
    assert all(F[x]==F[g[x]] for x in range(64))
    assert all(g[x]==g[x&(x-1)]^g[x&-x] for x in range(1,64))
all_pairs={tuple(zip(z,s,strict=True))
           for z in combinations([x for x in range(64) if not F[x]],2)
           for s in product((-1,1),repeat=2)}
remaining=set(all_pairs); reps=[]
while remaining:
    r=min(remaining)
    orbit={tuple(sorted((g[x],s) for x,s in r)) for g in G}
    assert orbit<=remaining
    reps.append(r)
    remaining-=orbit
assert len(all_pairs)==1012 and len(reps)==46
out.write_text(''.join(' '.join(f'{x}:{s}' for x,s in r)+'\n' for r in reps))
print(f'All {len(all_pairs)} signed zero pairs covered by {len(reps)} disjoint orbits.')
