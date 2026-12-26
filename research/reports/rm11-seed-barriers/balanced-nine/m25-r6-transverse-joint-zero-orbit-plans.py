"""After fixing a canonical signed side, quotient signed zero choices by its stabilizer."""
from itertools import combinations, product
from pathlib import Path
from sys import argv
base, group, bank, fz, out=argv[1:]
fz=int(fz)
F=list(map(int,Path(base).read_text().split()[1:65]))
G=[tuple(map(int,l.split())) for l in Path(group).read_text().splitlines()]
assert len(G)==144 and len(set(G))==144
for g in G:
    assert len(g)==64 and set(g)==set(range(64)) and g[0]==0
    assert all(F[x]==F[g[x]] for x in range(64))
    assert all(g[x]==g[x&(x-1)]^g[x&-x] for x in range(1,64))
Z=[x for x in range(64) if not F[x]]
allzero={tuple(zip(z,s,strict=True)) for z in combinations(Z,fz)
         for s in product((-1,1),repeat=fz)}
assert fz in (0,1,2) and len(allzero)==[1,46,1012][fz]
def im(a,g):
    return tuple(sorted((g[x],s) for x,s in a))
def txt(a):
    return ' '.join(f'{x}:{s}' for x,s in a)
ties=seen=groups=0
sp=set()
with Path(out).open('w') as f:
    for l in Path(bank).read_text().splitlines():
        r=tuple(tuple(map(int,w.split(':'))) for w in l.split())
        assert r==tuple(sorted(r)) and r not in sp
        assert all(0<=x<64 and abs(s)==1 and (not F[x] or F[x]==s) for x,s in r)
        sp.add(r);groups+=1
        H=[g for g in G if im(r,g)==r]
        assert H and 144%len(H)==0
        T=set(allzero)
        while T:
            z=min(T);orbit={im(z,g) for g in H}
            assert orbit<=T
            T-=orbit;seen+=len(orbit);ties+=1
            f.write(f'{txt(r)} | {txt(z)}\n')
assert seen==groups*len(allzero)
print(f'{groups} fixed banks, {seen} signed-zero choices covered by {ties} joint representatives.')
