"""Exact full-record overlap; no hash-only equality or inferred orbit counts."""
from pathlib import Path
from sys import argv
chart,budget,shards=map(int,argv[1:4])
want=list(map(int,argv[4:])) or list(range(shards))
assert len(set(want))==len(want) and all(0<=h<shards for h in want)
seen=set()
physical=0
for h in want:
    d=Path(f'k10-12/checkpoints/{chart}-{budget}-{h}-{shards}-m31-phase-table')
    p=d/'sealed/pins'
    n=0
    start=len(seen)
    for ln in p.open('rb'):
        assert ln.startswith(f'pin {budget} '.encode()) and ln.endswith(b'\n')
        seen.add(ln)
        n+=1
    assert n==int((d/'sealed/orbit').read_text().split()[-1])
    physical+=n
    print(f'shard {h} records {n} new {len(seen)-start}')
print(f'terminal physical {physical} distinct {len(seen)} duplicates {physical-len(seen)}')
