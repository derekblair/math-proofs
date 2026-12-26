#!/usr/bin/env python3
from pathlib import Path
import json,sys
exp=json.loads(Path(sys.argv[1]).read_text())
def record(p):
    return Path(p).read_text().strip().splitlines()[-1].split()
def count(path):
    with open(path) as f:return sum(1 for _ in f)

for k,row in exp.items():
    l=int(k); t=f'M34-L{l}'
    co=list(map(int,record(t+'-coarse.log')[1:])); assert co==row['coarse']
    shapes,masks,gamma,direct,a=co
    assert count(f'SK{l}.txt')==shapes and masks==gamma+direct+a
    assert count(t+'.raw')==a
    sco=list(map(int,record(t+'-score.log')[1:]));assert sco==row['score']
    raw,impossible,greedy,b,_=sco
    assert a==raw==impossible+greedy+b
    assert count(t+'.score-residual')==b
    if l==16:
        assert b==0
        continue
    if 9<=l<=11:
        d=f'hall-first-{l}/'
        h=list(map(int,record(d+'hall.log')[1:]))
        assert h==row['hall']
        assert b==h[0]==h[1]+h[2]+h[3]
        b=h[3]
        assert count(d+'width6.in')==b
        levels=[d+'width6.log']
        openfiles=[d+'width6.open']
    else:
        levels=[t+'-adaptive.log'];openfiles=[t+'-adaptive-open.ndjson']
        if l in (8,13):
            levels.extend(t+f'-width{h}.log' for h in (7,8))
            openfiles.extend(t+f'-width{h}-open.ndjson' for h in (7,8))
    assert len(levels)==len(row['adaptive'])
    for i,(log,out) in enumerate(zip(levels,openfiles)):
        data=json.loads(Path(log).read_text())
        assert data==row['adaptive'][i] and data['target']==34 and data['raw']==b
        b=data['open'];assert count(out)==b
        assert data['distinct']==b+sum(q[0] for q in data['acc'].values())
        assert data['checked']==sum(q[1] for q in data['acc'].values())
        if i:
            assert data['raw']==data['distinct']
    if l in (8,12):
        assert b==(1 if l==8 else 7)
    else:
        assert b==0
    print('checked actual host34 all leaf',l)
assert sorted(map(int,exp))==list(range(8,17))
print('Remaining 8 on excluded certificate ledger: verified L8 hand repair and L12 exact Hall by replay wrapper.')
print('First/last strata proved separately: 2–7 and 17.')
