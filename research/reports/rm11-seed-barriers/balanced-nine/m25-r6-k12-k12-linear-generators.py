from pathlib import Path
from sys import argv,stderr
G={tuple(map(int,l.split())) for l in Path(argv[1]).read_text().splitlines()}
ident=tuple(range(64))
assert ident in G and len(G)==144
def comp(a,b):return tuple(a[x] for x in b)
def group(gen):
    seen={ident};todo=[ident]
    for a in todo:
        for b in gen:
            c=comp(a,b)
            if c not in seen:seen.add(c);todo.append(c)
    return seen
gens=[];closed=group(gens)
while G-closed:
    h=max(G-closed,key=lambda x:(len(group(gens+[x])),x))
    gens.append(h);closed=group(gens)
    assert closed<=G
assert closed==G
for g in gens:print(*g)
print(f'{len(gens)} generators for all {len(G)} maps',file=stderr)
