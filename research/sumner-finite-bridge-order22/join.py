"""Verify a disjoint partition of raw centered normalizations for n=22."""
from pathlib import Path
from collections import Counter
import json

names=[f's1-{i}' for i in range(4)]+['s2-2','s3-3','s4-5','s6-11']
expect={1:3366058,2:654628,3:384915,4:253380,5:197847,6:163520,7:149526,
        8:139788,9:148300,10:141356,11:342860}
counts=Counter(); direct=Counter(); adaptive=Counter(); compares=Counter(); residue={}
reported=[]; pending=[]; filtered=0
for n in names:
    p=Path(n+'.json')
    if not p.is_file() or p.stat().st_size==0:
        pending.append(n);continue
    x=json.loads(p.read_text())
    assert (x['n'],x['d'],x['target'])==(22,10,41)
    if n.startswith('s1-'):
        a=int(n[-1]); assert (x['tLo'],x['tHi'],x['a'],x['m'])==(1,1,a,4)
        expected={'1':(expect[1]+3-a)//4}
    else:
        lo,hi=map(int,n[1:].split('-'))
        assert (x['tLo'],x['tHi'],x['a'],x['m'])==(lo,hi,0,1)
        expected={str(t):expect[t]-int(t==11) for t in range(lo,hi+1)}
    assert x['filter']==int(n=='s6-11')
    filtered+=x['filter']
    assert x['seen']==expected,(n,x['seen'],expected)
    assert sum(x['seen'].values())==sum(x['direct'].values())+sum(x['adaptiveCount'].values())+len(x['missed'])
    for cls in x['missed']:
        assert cls['key'] not in residue
        residue[cls['key']]=cls
    reported.append(n)
    counts.update(x['seen']); direct.update(x['direct'])
    adaptive.update(x['adaptiveCount']); compares.update(x['comparisons'])
print(json.dumps(dict(shards=reported,pending=pending,tally=counts,total=sum(counts.values()),filtered=filtered,
                      direct=sum(direct.values()),adaptive=sum(adaptive.values()),
                      comparisons=sum(compares.values()),adaptiveByShard=adaptive,
                      residues=len(residue)),indent=2))
Path('RESIDUES.json').write_text(json.dumps(list(residue.values()),indent=2))
