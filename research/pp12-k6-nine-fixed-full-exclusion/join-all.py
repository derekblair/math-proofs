"""Exact disjoint count-map merge of the independently replayed f=9 packets."""
import re
from ast import literal_eval
from pathlib import Path
from f9 import M, types9

packets = [
    ('f9-loop6-root',7,264),
    ('f9-42-same',2,296), ('f9-42-split',7,792),
    ('f9-42-c6-opp',11,1580), ('f9-42-c6-adj',8,1756), ('f9-42-c6-dist2',10,3600),
    ('f9-222-c6-333',23,2517), ('f9-222-c33-cross3',28,2555),
    ('f9-222-c33-cross1',14,2940), ('f9-222-c6-122',41,13600),
    ('LAST',83,17426)
]
seen = {}
for name, size, population in packets:
    p = Path('INDEPENDENT.log' if name == 'LAST' else f'PREDECESSORS/{name}.log')
    rows = {}
    for line in p.read_text().splitlines():
        k, shape, n, hist = line.split(' ',3)
        k, shape, n = int(k), int(shape), int(n)
        assert k not in rows and k not in seen
        hist = literal_eval(hist)
        assert n == hist.get(1,0)
        rows[k] = shape, n, hist
    assert (len(rows),sum(r[1] for r in rows.values())) == (size,population)
    seen.update(rows)
    if name == 'LAST':
        last = rows
    print(name, size, population)

primary = {}
for line in Path('CENSUS.log').read_text().splitlines():
    m = re.fullmatch(r'(\d+) ([01]) \d+ \d+ \([^)]*\) (\{.*\})',line)
    if m:
        k, shape, hist = m.groups()
        k, shape, hist = int(k), int(shape), literal_eval(hist)
        assert k not in primary
        primary[k] = shape, hist.get(1,0), hist
assert primary == seen
assert set(seen) == set(range(234)) and sum(r[1] for r in seen.values()) == 47326
counts = {}
for k,(tag,C,CE,S,H,o) in enumerate(types9()):
    if k not in last:
        continue
    assert tag == 0
    pairs = [M[i][0] for i in S if M[i][0]]
    assert sorted(map(len,pairs)) == [2,2,2]
    d = sorted(min(delta,6-delta) for u,v in pairs for delta in [abs(C[0].index(u)-C[0].index(v))])
    key = ''.join(map(str,d))
    counts.setdefault(key,[]).append(last[k][1])
assert {k:(len(v),sum(v)) for k,v in counts.items()} == {'111':(18,3600),'113':(35,6002),'223':(30,7824)}
for k,v in sorted(counts.items()):
    print('final-profile',k,len(v),sum(v))
print('disjoint full f9 roster',len(seen),sum(r[1] for r in seen.values()))
