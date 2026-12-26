"""Check that independently replayed rooted receipts partition the entire f=7 roster.

Usage: python3 join-f7.py SUPPORTS.log NINE.log '1880:1880:/packet' ...
Use one argument for each feasible unordered support pair; paths are its exact
published scope directories as extracted from the source archive. This joins
receipts; it does not replace replay of the rooted source for each scope.
"""
from collections import Counter
from pathlib import Path
from ast import literal_eval
import re
import sys

support, nine = map(Path, sys.argv[1:3])
feasible = {}
impossible = set()
raw = support.read_text().splitlines()
assert len(raw) == 16 and raw[0] == 'unordered support-pair classes 15 out of 2485 labeled pairs'
for line in raw[1:]:
    i, a, b, orbit, stabilizer, ca, cb, shared, rank, states = line.split()
    p = tuple(sorted((int(a), int(b))))
    assert p not in feasible and p not in impossible
    if rank == 'None':
        assert int(states)==0 and p==(5905,5905)
        impossible.add(p)
    else:
        assert int(states) in (256,512)
        feasible[p] = (int(ca),int(cb),int(shared))
assert len(feasible)==14 and impossible=={(5905,5905)}
counts = {(1880,1880):10, (5905,6354):37,
          (1880,5905):57, (1880,6354):142, (1880,28707):107}
for line in nine.read_text().splitlines():
    if line.startswith('skeleton-equality '):
        _, b, n=line.split()
        p=(1880,int(b)); assert p not in counts
        counts[p]=int(n)
assert set(counts)==set(feasible) and sum(counts.values())==1052

found={}
for s in sys.argv[3:]:
    a,b,p=s.split(':',2); k=tuple(sorted((int(a),int(b))))
    assert k in feasible and k not in found
    p=Path(p); rows=(p/'INDEPENDENT.log').read_text().splitlines()
    seen={}; phases=Counter()
    for l in rows:
        m=re.fullmatch(r'(\d+) (\([^)]*\)) (\d+) (?:True |False )?(\d+) (\{.*\})',l)
        if m is None:continue
        j,profile,h,n,hist=m.groups()
        j,h,n=map(int,(j,h,n))
        assert j not in seen and h>=1
        assert literal_eval(hist).get(1,0)==n
        seen[j]=n;phases[literal_eval(profile)]+=n
    assert set(seen)==set(range(counts[k]))
    n=sum(seen.values())
    assert int(rows[-1].split()[-1])==n>0
    audits=(p/'AUDIT.log').read_text().splitlines()
    assert len(audits)==2
    for solver,row in zip(('primary','alternate'),audits):
        assert row.startswith(f'{solver} cases {n} ')
        cells=literal_eval(row.split('certificate types ')[1].split(' domains per pack')[0])
        assert sum(x[1] for x in cells)==n
        assert literal_eval(row.split('quartets ')[1])[-1]==0
    found[k]=n
for p,n in sorted(found.items()):
    print(*p,counts[p],n)
assert set(found)==set(feasible)
print('full f7 viable support orbits',len(found),'impossible support orbits',len(impossible),
      'skeletons',sum(counts.values()),'free representatives',sum(found.values()))
