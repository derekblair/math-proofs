#!/usr/bin/env python3
import hashlib, json, sys
from pathlib import Path
if not __debug__: raise RuntimeError('keep assertions')
base,other,ranges=map(Path,sys.argv[1:])
def sh(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def rd(p):return json.loads(p.read_text())
files=['split-affine.js','affine-f3.js','run-f3.js','cold-f3.sh']
expected={n:sh(Path(__file__).resolve().parent/n) for n in files}
done=[];missing=[];solver_us=0;literal_us=0
for line in ranges.read_text().splitlines():
    a,b=map(int,line.split())
    f=other/f's1-{a}-{b}.f3.json'; l=base/f's1-{a}-{b}.done.json'
    if not f.is_file():missing.append([a,b]);continue
    x,y=rd(f),rd(l)
    assert (x['lo'],x['hi'])==(y['key']['lo'],y['key']['hi'])==(a,b)
    assert x['exactMatch'] and x['source']==expected and x['baselineReceiptSHA256']==sh(l)
    assert all(x[k]==y[k] for k in ['manifestSHA256','stdoutSHA256','summary'])
    assert x['summary']['charts']==b-a
    done.append([a,b,x['manifestSHA256'],x['stdoutSHA256']])
    solver_us+=x['time']['usage']['userCPUTime'];literal_us+=y['resources']['userCPUTime']
print(json.dumps({'matched':sum(b-a for a,b,*_ in done),'missing':missing,
                  'sha':hashlib.sha256(json.dumps(done,separators=(',',':')).encode()).hexdigest(),
                  'F3UserCPU':solver_us/10**6,'literalUserCPU':literal_us/10**6},sort_keys=True))
