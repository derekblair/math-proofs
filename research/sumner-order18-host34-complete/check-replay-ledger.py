#!/usr/bin/env python3
from pathlib import Path
import json,sys
MODELS={3:2,4:4,5:17,6:108,7:1343,8:25096}
root=Path('.')
def last(p):
    return (root/p).read_text().strip().splitlines()[-1].split()
def rows(p):
    return {(q['i'],q['m']) for q in map(json.loads,(root/p).read_text().splitlines())}
for l in map(int,sys.argv[1:]):
    t=f'M34-L{l}'
    _,shape,total,gamma,direct,raw=last(t+'-coarse.log')
    shape,total,gamma,direct,raw=map(int,(shape,total,gamma,direct,raw))
    assert total==gamma+direct+raw
    assert len((root/f'SK{l}.txt').read_text().splitlines())==shape
    _,n,b,r,s,_=last(t+'-score.log')
    n,b,r,s=map(int,(n,b,r,s))
    assert n==raw==b+r+s
    if not s:
        print(l,'closed before adaptive')
        continue
    logs=[(root/(t+'-adaptive.log'),root/(t+'-adaptive-open.ndjson'))]
    active=None
    for h in (7,8):
        log=root/(t+f'-width{h}.log')
        if log.is_file() and log.stat().st_size:
            logs.append((log,root/(t+f'-width{h}-open.ndjson')))
    passes=0
    checks=0
    for j,(f,u) in enumerate(logs):
        if not f.is_file() or not f.stat().st_size:
            print(l,'adaptive pending',s);break
        d=json.loads(f.read_text())
        assert d['target']==34
        assert d['raw']==s
        if active is not None:
            h=j+6
            ix={(int(a),int(b)) for a,b in map(str.split,(root/(t+f'-width{h}-in.txt')).read_text().splitlines())}
            assert ix==active and d['raw']==d['distinct']
        assert d['distinct']==d['open']+sum(x[0] for x in d['acc'].values())
        assert d['checked']==sum(x[1] for x in d['acc'].values())
        for h,(mass,m) in d['acc'].items():
            assert m==mass*MODELS[int(h)]
            if j: assert int(h)==j+6
        new=rows(u)
        assert len(new)==d['open']
        if active is not None: assert new<=active
        active=new;s=len(active)
        passes+=d['distinct']-s;checks+=d['checked']
    else:
        print(l,'open',s,'exact-adaptive-passes',passes,'model-checks',checks)
