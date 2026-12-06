#!/usr/bin/env python3
"""Validate complete recorded first-pass coverage against generated profile keys."""
from pathlib import Path
import sys
rows=Path(sys.argv[1]).read_text().splitlines()
expected={}
for q in range(14,9,-1):
    p=Path(f'q{q}-u107-exact.txt')
    for line in p.read_text().splitlines():
        expected[tuple(map(int,line.split()))]=0
assert len(expected)==200
seen=set()
for line in rows:
    if not line.startswith('q '): continue
    s=line.split()
    key=tuple(map(int,[s[1],*s[3:7],*s[8:12]]))
    assert key in expected and key not in seen,line
    assert s[-2]=='four' and int(s[s.index('topology')+1])>0,line
    if key==(10,9,8,8,8,6,2,2,2):
        assert int(s[-1])==26880,line
    else:
        assert int(s[-1])==0,line
    seen.add(key)
assert set(expected)==seen
print('RECORDED: all 200 scopes accounted for; one raw support survivor')
