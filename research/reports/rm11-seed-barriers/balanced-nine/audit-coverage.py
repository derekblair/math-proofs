"""Reconcile exact terminal ledgers; do not count partial or duplicate runs."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import re
root=Path(__file__).resolve().parent/'k10-12'
jobs=[tuple(map(int,x.split())) for x in (root/'local.jobs').read_text().splitlines()]
assert len(jobs)==len({(j,k) for j,k,w in jobs})==167
p1=re.compile(r'terminal '+' '.join([r'(\d+)']*7))
p2=re.compile(r'terminal sym (\d+) rows (\d+) capacity (\d+) orbits (\d+)')
p3=re.compile(r'terminal 12 0 rows (\d+) tests (\d+) live (\d+)')
def read(p):
    x=p.read_text().splitlines()
    assert len(x)>=3, p
    a,b,c=(tuple(map(int,m.fullmatch(line).groups())) for m,line in zip((p1,p2,p3),(x[0],x[1],x[-1]),strict=True))
    assert a[2]>=a[3]>=a[4]>=a[5]>=a[6]==b[1]>=b[2]>=b[3]==c[0] and c[1]>=c[2]==len(x)-3,p
    return a,b,c
def samedomain(x,y):
    # Nominal right leaves may differ under safe prefix pruning.
    return (x[0][:1]+x[0][2:],x[1:])==(y[0][:1]+y[0][2:],y[1:])
done={}
part=[]
for j,k,w in jobs:
    prefix=f'{j}-{k}'
    q=root/'results'
    full=[read(p) for p in (q/f'{prefix}-0-1-{v}.log' for v in ('m31-packed-cache','m31-right-xor-gate','m31-orbit-mask','m31-phase-table','m31-right-three-planes')) if p.is_file()]
    if full: assert all(samedomain(full[0],x) for x in full[1:]),prefix
    partition=None
    for n in (2,4,8,16,32,64,128):
        groups=[]
        for variant in ('m31-right-xor-gate','m31-orbit-mask','m31-phase-table','m31-right-three-planes'):
            files=[q/f'{prefix}-{s}-{n}-{variant}.log' for s in range(n)]
            pp={s:read(p) for s,p in enumerate(files) if p.is_file()}
            if pp and len(pp)<n:part.append((j,k,len(pp),n,variant))
            groups.append(pp)
        for old,new in combinations(groups,2):
            for s in old.keys() & new.keys():
                assert old[s]==new[s],(prefix,n,s)
        complete=[p for p in groups if len(p)==n]
        if complete:
            assert partition is None,prefix
            # Orbit counts and mean-test counts can repeat across partitions.
            parts=complete[0].values()
            partition=(sum(a[2] for a,_,_ in parts),sum(c[1] for _,_,c in parts),sum(c[2] for _,_,c in parts))
    if full:
        a,b,c=full[0]
        if partition is not None:
            assert a[2]==partition[0] and (c[2]==0)==(partition[2]==0),prefix
        done[j,k]=(a[2],c[1],c[2],'full')
    elif partition is not None:
        done[j,k]=(*partition,'partition')
for (j,k),(pair,tests,live,kind) in done.items():
    print(f'closed-search {j:3} {k} {kind:9} pairs {pair} tests {tests} live {live}')
for k,total in sorted(Counter(k for j,k,w in jobs).items()):
    band=[v for (j,b),v in done.items() if b==k]
    print(f'band {k} total {total} terminal {len(band)} zero {sum(v[2]==0 for v in band)} live {sum(v[2]>0 for v in band)}')
for j,k,c,n,variant in part:
    print(f'incomplete-partition {j} {k} {c}/{n} {variant}')
