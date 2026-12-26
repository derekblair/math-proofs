#!/usr/bin/env python3
"""Check exact deterministic host36 prefix through width six, not eventual closure."""
from collections import defaultdict
from pathlib import Path
import hashlib,json,sys
P=Path(sys.argv[1])
science=Path(__file__).resolve().parent
C={int(x[0]):tuple(map(int,x[1:3])) for x in (z.split() for z in (P/'SHAPES-CONTROL.log').read_text().splitlines())}
U={l:int(n) for l,n,*_ in [list(map(int,z.split())) for z in (science/'CENSUS19.log').read_text().splitlines() if not z.startswith('TOTAL')]}
F={l:(P/f'SK{l}.txt').read_text().splitlines(keepends=True) for l in range(8,17)}
R=defaultdict(list)
open_out=[]
deferred=[]
running=[]
tally=defaultdict(lambda:[0]*10)
def ints(name):
    return list(map(int,(P/name).read_text().strip().splitlines()[-1].split()[1:]))
for l,a,b,g,sk in (line.split() for line in (P/'SHARDS.tsv').read_text().splitlines()):
    l,a,b,g=map(int,(l,a,b,g))
    assert (P/sk).read_text().splitlines(keepends=True)==F[l][a:b]
    R[l].append((a,b,g))
    stem=f'runs/L{l}-{a}'
    if not (P/(stem+'.done')).exists():
        running.append((l,a,b,g));continue
    for row in (P/(stem+'.sha256')).read_text().splitlines():
        want,path=row.split()
        h=hashlib.sha256()
        with (P/path).open('rb') as f:
            while buf:=f.read(1<<20):h.update(buf)
        assert want==h.hexdigest(),path
    shape,total,gamma,direct,raw=ints(stem+'.coarse.log')
    assert (shape,total)==(b-a,g) and gamma+direct+raw==total
    ri,ri_bad,greedy,score,mb=ints(stem+'.score.log')
    assert ri==raw==ri_bad+greedy+score
    hi,hi_bad,hall,narrow,mh=ints(stem+'.hall.log')
    assert hi==score==hi_bad+hall+narrow
    if (P/(stem+'.deferred')).exists():
        deferred.append((l,a,b,narrow))
        continue
    d=json.loads((P/(stem+'.ada.log')).read_text())
    assert d['target']==36 and d['raw']==narrow
    assert d['distinct']==d['open']+sum(x[0] for x in d['acc'].values())
    assert d['checked']==sum(x[1] for x in d['acc'].values())
    models={3:2,4:4,5:17,6:108}
    assert all(x[0]*models[int(w)]==x[1] for w,x in d['acc'].items())
    op=[json.loads(x) for x in (P/(stem+'.open')).read_text().splitlines()]
    assert len(op)==d['open']
    for x in op:
        assert 0<=x['i']<b-a and 0<=x['m']<1<<18
        x['start']=a;x['j']=a+x['i'];x['leaf']=l
        open_out.append(x)
    use=[1,shape,total,raw,score,narrow,d['distinct'],d['checked'],d['open'],hall]
    tally[l]=[u+v for u,v in zip(tally[l],use)]
for l in range(8,17):
    prev=tot=0
    for a,b,g in sorted(R[l]):
        assert a==prev<b
        prev=b;tot+=g
    assert prev==U[l]==C[l][0] and tot==C[l][1]
for l,t in sorted(tally.items()):print(l,'shards shapes labels raw score narrow canonical checks open hall',*t)
with (P/'OPEN36.ndjson').open('w') as f:
    for x in sorted(open_out,key=lambda x:(x['leaf'],x['j'],x['m'])):f.write(json.dumps(x,separators=(',',':'))+'\n')
assert len({(x['leaf'],x['key']) for x in open_out})==len(open_out)
print('remaining',dict(running=len(running),deferred=len(deferred),width6_open=len(open_out)))
for x in deferred:print('DEFERRED',*x)
if not running and not deferred:print('PREFIX36 THROUGH WIDTH6 VERIFIED')
