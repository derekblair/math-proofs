#!/usr/bin/env python3
from pathlib import Path
import os,sys,json,hashlib
from decimal import Decimal
def sha(p):
    with Path(p).open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def ints(path,prefix):
    rows=[x for x in path.read_text().splitlines() if x.startswith(prefix+' ')]
    assert len(rows)==1,(path,rows)
    return list(map(int,rows[0].split()[1:]))
def line_count(p):
    with p.open('rb') as f:return sum(q.count(b'\n') for q in iter(lambda:f.read(1<<20),b''))
command,work,l,a,b,g,sh,source,solver=sys.argv[1:]
D=Path(work);l,a,b,g=map(int,(l,a,b,g));F=Path(sh)
expected={"version":1,"tree":20,"actual_host":38,"leaf":l,"start":a,"stop":b,
 "grouped_mass":g,"shape_path":str(F),"shape_sha256":sha(F),"source_manifest_sha256":source,"solver":solver}
mp=D/'manifest.json'
assert b-a<=1024 and line_count(F)==b-a and 9<=l<=17
if command=='resume':
    if not mp.exists():sys.exit(2)
    x=json.loads(mp.read_text())
    assert all(x[k]==v for k,v in expected.items())
    assert x['status'] in ('PREFIX-VERIFIED','DEFERRED')
    for f,h in x['artifacts_sha256'].items():assert sha(D/f)==h,(f,h)
    sys.exit(0)
assert command in ('commit','deferred')
co=ints(D/f'{l}-coarse.log','COMPLETE')
sc=ints(D/f'{l}-score.log','SCORE-PREFIX')
ha=ints(D/f'{l}-hall.log','HEART-HALL')
en=ints(D/'enhanced.log','HEART-HALL')
body=json.loads((D/'stream.json').read_text()); meta=body['stream_checks']
assert [body['tree'],body['host'],body['leaf']]==[20,38,l]
assert co[:2]==[b-a,g] and sum(co[2:])==g
assert co[-1]==sc[0]==meta['raw'][1]==sc[1]+sc[2]+sc[3]
assert sc[3]==ha[0]==meta['score'][1]==ha[1]+ha[2]+ha[3]
assert ha[3]==en[0]==meta['hall'][1]==line_count(D/f'{l}.hall')==en[1]+en[2]+en[3]
assert meta['hall'][2]==sha(D/f'{l}.hall')
assert line_count(D/'narrow.txt')==en[3]
models={3:2,4:4,5:17,6:108}
files=[f'{l}-{s}.log' for s in ('coarse','score','hall')]+[f'{l}.hall','stream.json','stream.time','enhanced.log','narrow.txt']
out={**expected,'streams':meta,'coarse':co,'score':sc,'hall':ha,'enhanced':en}
if command=='commit':
    ada=json.loads((D/'adaptive.log').read_text())
    assert ada['target']==38 and ada['raw']==en[3] and ada['open']==line_count(D/'open.ndjson')
    assert ada['distinct']==ada['open']+sum(x[0] for x in ada['acc'].values())
    assert ada['checked']==sum(x[1] for x in ada['acc'].values())
    assert all(x[1]==models[int(h)]*x[0] for h,x in ada['acc'].items())
    for x in map(json.loads,(D/'open.ndjson').read_text().splitlines()):
        assert 0<=x['i']<b-a and 0<=x['m']<(1<<19)
    out['status']='PREFIX-VERIFIED';out['adaptive']=ada
    files+=['adaptive.log','open.ndjson','adaptive.time']
else:
    out['status']='DEFERRED';out['reason']=(D/'deferred.txt').read_text().strip()
    files+=['deferred.txt']
out['artifacts_sha256']={f:sha(D/f) for f in files}
out['allocated_output_bytes']=sum((D/f).stat().st_blocks*512 for f in files)
tmp=D/'manifest.tmp'
with tmp.open('w') as f:
    f.write(json.dumps(out,sort_keys=True,separators=(',',':'))+'\n')
    f.flush();os.fsync(f.fileno())
os.replace(tmp,mp)
