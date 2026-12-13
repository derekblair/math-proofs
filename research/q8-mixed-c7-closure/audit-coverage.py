"""Audit six already extracted coverage packets, in increasing ID order."""
from pathlib import Path
from hashlib import sha256
import json
import re
import sys

assert len(sys.argv)==7
root,*others=map(Path,sys.argv[1:])
want='f479c6ffc33fdee8142e691d3cd1da9e8c5397c6994c58b614c65ccb1986decb'
for p in (root,*others):
    raw=(p/'repairs.json').read_bytes()
    assert len(json.loads(raw))==205 and sha256(raw).hexdigest()==want
ids=[int(l.split()[0]) for p in (root/'counts.log',root/'shape10-counts.log')
     for l in p.read_text().splitlines()]
total=visits=0
for p in (root/'exact.log',root/'shape10-exact.log'):
    rows=[q.split() for q in p.read_text().splitlines()]
    terms=[(x,int(y),int(z)) for x,y,z in rows if x!='TOTAL']
    assert len({x for x,_,_ in terms})==len(terms)
    assert all(y==0 and z>=1 for _,y,z in terms)
    n=len(terms)
    v=sum(z for _,_,z in terms)
    assert rows[-1]==['TOTAL',str(n),str(v)]
    total+=n
    visits+=v
for p in others:
    lines=(p/'exact-check.log').read_text().splitlines()
    ids.extend(int(l.split()[1]) for l in lines[:-1])
    assert lines[-1].endswith('feasible=0')
    total+=int(re.search(r'terminal=(\d+)',lines[-1])[1])
    visits+=int(re.search(r'visits=(\d+)',lines[-1])[1])
assert ids==list(range(205)) and total==87479 and visits==27291077
print(f'{len(ids)} unique repair types; {total} terminal models; {visits} visits; zero feasible')
