"""Literal quotient-linear orbit partition and re-expansion for a transverse signed bank."""
from pathlib import Path
from sys import argv
mode,bp,gp,rawp,inpath,outpath=argv[1:]
F=list(map(int,Path(bp).read_text().split()[1:65]))
G=[list(map(int,l.split())) for l in Path(gp).read_text().splitlines()]
assert len(G)==144 and len({tuple(g) for g in G})==144
for g in G:
    assert len(g)==64 and set(g)==set(range(64))
    assert all(F[x]==F[g[x]] for x in range(64))
    assert g[0]==0 and all(g[x]==(g[x&(x-1)]^g[x&-x]) for x in range(1,64))
def key(s):
    return tuple(sorted(tuple(map(int,t.split(':'))) for t in s.split()))
def txt(r):
    return ' '.join(f'{x}:{s}' for x,s in r)
def im(r,g):
    return tuple(sorted((g[x&63]+(x&64),s) for x,s in r))
raw={key(l) for l in Path(rawp).read_text().splitlines()}
assert all(0<=x<64 and abs(s)==1 and (not F[x] or F[x]==s) for r in raw for x,s in r)
T=set(raw); R=set()
for r in sorted(raw):
    if r not in T:
        continue
    pool={im(r,g) for g in G}
    assert pool<=T
    R.add(r);T-=pool
assert not T
if mode=='reduce':
    Path(outpath).write_text(''.join(txt(r)+'\n' for r in sorted(R)))
    print(f'banks {len(raw)} orbit representatives {len(R)}')
elif mode in ('expand','expand-active'):
    S=set()
    for l in Path(inpath).read_text().splitlines():
        assert l.startswith('pin 14 64 0 ')
        r=key(l[12:]); assert len(r)==14
        assert tuple((x&63,s) for x,s in r if (x<64)==(mode=='expand-active')) in R
        S.update(im(r,g) for g in G)
    Path(outpath).write_text(''.join('pin 14 64 0 '+txt(r)+'\n' for r in sorted(S)))
    print(f'orbit re-expansion {len(S)} pins')
else:raise ValueError(mode)
