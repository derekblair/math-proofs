#!/usr/bin/env python3
from pathlib import Path
import sys
sets=[]
for row in Path('hist.log').read_text().splitlines():
    t=row.split(); assert t[0]=='cost'
    sets.append({int(x.split(':')[0]) for x in t[2:]})
assert sets==[{21},{17,20,23,26},{13,16,19,22,25,28},
              {12,15,18,21,24,27,30},{11,14,17,20,23,26,29}]
expected=[]
for q,n in [(18,36),(17,55),(16,37),(15,23),(14,11),(13,8),(12,1),
            (11,0),(10,0),(9,0),(8,0),(7,0),(6,0)]:
    cases=Path(f'q{q}-u104-explore.txt').read_text().splitlines()
    assert len(cases)==n
    expected.extend(tuple(map(int,r.split())) for r in cases)
assert len(expected)==171 and len(set(expected))==171
rows=Path(sys.argv[1]).read_text().splitlines()
assert len(rows)==2*len(expected)
cnt=0
for r,c in enumerate(expected):
    p,w=rows[2*r:2*r+2]
    t=p.split();k=w.split()
    assert t[0]=='phase-test' and t[2:]==['shared-parity','0','full','0'],p
    assert k[0]=='q' and int(k[k.index('topology')+1])>0
    assert c==tuple(map(int,[k[1],*k[3:7],*k[8:12]])),w
    cnt+=int(t[1])
assert cnt==336896
print('RECORDED: 171 complete exact cost scopes, 336896 phase tests, zero matches')
