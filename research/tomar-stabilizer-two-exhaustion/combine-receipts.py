#!/usr/bin/env python3
"""Check exact disjoint extent; never infer coverage from a started attempt."""
import collections, hashlib, json, sys
from pathlib import Path
if not __debug__: raise RuntimeError("do not disable assertions")
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
if len(sys.argv)!=4:
    sys.exit('usage: combine-receipts.py DIRECTORY LO HI')
base=Path(sys.argv[1]);lo,hi=map(int,sys.argv[2:])
assert 0<=lo<hi<=62643
here=Path(__file__).resolve().parent
files=['worker.js','run-s2.js','manifest-s2.js','generic-chart.js','project.js','affine.js','grid-order.js']
source=[[p,sha(here/p)] for p in files]
master='15e6ed9fba4bbc2bf3249062a4cdc32224afdd208394dbc8e4ef4e199f48620a'
good=[]; census=collections.Counter()
for p in base.glob('s2-*.done.json'):
    d=json.loads(p.read_text()); k=d['key']; a,b=k['lo'],k['hi']
    if b<=lo or hi<=a: continue
    assert k=={'scope':'tomar-s2-v1','lo':a,'hi':b,'master':master,'source':source}
    assert p.name==f's2-{a}-{b}.done.json' and lo<=a<b<=hi
    start=base/f"s2-{a}-{b}.{d['attempt']}.start.json"
    s=json.loads(start.read_text())
    assert s['key']==k and s['attempt']==d['attempt']
    z=d['summary']
    assert z['charts']==b-a==z['pre']+z['empty']+z['nonempty']
    assert z['exteriors']==z['inside']+z['cover']+z['support']+z['survivors']
    assert z['survivors']==sum(len(h['candidates']) for h in d['hard'])
    assert all(len(d[f])==64 and all(c in '0123456789abcdef' for c in d[f])
               for f in ['manifestSHA256','stdoutSHA256'])
    good.append((a,b,d['manifestSHA256'],d['stdoutSHA256']))
    census.update(z)
r=lo; gaps=[]
for a,b,_,_ in sorted(good):
    assert r<=a, 'overlapping completed receipts'
    if r<a: gaps.append([r,a])
    r=b
if r<hi: gaps.append([r,hi])
fingerprint=hashlib.sha256(json.dumps(sorted(good),separators=(',',':')).encode('ascii')).hexdigest()
print(json.dumps({'lo':lo,'hi':hi,'done':len(good),'scopeDigest':fingerprint,
                  'gaps':gaps,'census':dict(census),'allExcluded':not gaps and census['survivors']==0},sort_keys=True))
