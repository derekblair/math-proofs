#!/usr/bin/env python3
import collections, json, sys
from pathlib import Path
if not __debug__: raise RuntimeError("do not disable assertions")
def rows(f):
    return [json.loads(s) for s in Path(f).read_text().splitlines()]
sample=rows('MANIFEST.log'); seen={}; buckets=collections.defaultdict(collections.Counter)
logs=sys.argv[1:] or [f'RUN{i}.log' for i in range(4)]
for filename in logs:
    for x in rows(filename):
        i=x['i']
        assert i not in seen and sample[i]['id']==x['id'], (i,x)
        seen[i]=x
assert sorted(seen)==list(range(len(sample))), 'not a completed pilot'
def band(x):
    return 2**(x.bit_length()-1)
for s in sample:
    x=seen[s['i']]; B=buckets[band(s['length'])]; B['charts']+=1; B['lineChecks']+=x['lines']
    if 'pre' in x:
        assert x['pre']['missing']>0
        B['pre']+=1
        continue
    assert sum(x['signs'])==x['ext']==sum(x['losses'].values())+len(x['survives'])
    if not x['ext']: B['empty']+=1
    for a,b in x['losses'].items(): B[a]+=b
    B['ext']+=x['ext']; B['survivors']+=len(x['survives'])
print(json.dumps({"total":dict(sum(buckets.values(),collections.Counter())),
                  "packetCount":len({tuple(s['packet']) for s in sample}),
                  "byPacketSizeFloorPow2":dict(sorted(buckets.items()))},sort_keys=True))
