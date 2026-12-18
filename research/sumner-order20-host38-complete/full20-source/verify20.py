#!/usr/bin/env python3
from collections import defaultdict
from pathlib import Path
import json,hashlib,sys
P=Path(sys.argv[1]); mode=sys.argv[2] if len(sys.argv)>2 else 'batch'
def sha(x):
 with x.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
pending=[];deferred=[];opened=[];D=defaultdict(lambda:[0]*10);T=defaultdict(int)
for L,a,b,g,sk in (line.split() for line in (P/'SHARDS.tsv').read_text().splitlines()):
 l,a,b,g=map(int,(L,a,b,g));task=f'runs/L{l}-{a}'; w=P/task;T[l]+=g
 z=w/'manifest.json'
 if not z.exists():pending.append((l,a,b,g));continue
 o=json.loads(z.read_text())
 assert [o['tree'],o['actual_host'],o['leaf'],o['start'],o['stop'],o['grouped_mass'],o['solver']]==[20,38,l,a,b,g,mode]
 assert o['shape_path']==sk and o['shape_sha256']==sha(P/sk)
 for s,want in o['artifacts_sha256'].items():assert sha(w/s)==want,(task,s)
 if o['status']=='DEFERRED':deferred.append((l,a,b,o['enhanced'][3],o['reason']));continue
 assert o['status']=='PREFIX-VERIFIED'
 u=o['adaptive']; ol=[json.loads(f) for f in (w/'open.ndjson').read_text().splitlines()]
 assert len(ol)==u['open']
 for x in ol:x.update(leaf=l,start=a,global_shape=a+x['i']);opened.append(x)
 v=[1,b-a,g,o['coarse'][4],o['score'][3],o['hall'][3],o['enhanced'][3],u['distinct'],u['checked'],u['open']]
 D[l]=[x+y for x,y in zip(D[l],v)]
assert len({(x['leaf'],x['key']) for x in opened})==len(opened)
for l,v in sorted(D.items()):print(l,'shards shapes labels raw score legacyHall enhanced unique checked open',*v,flush=True)
print('remaining',dict(pending=len(pending),deferred=len(deferred),width6_open=len(opened)),flush=True)
for d in deferred:print('DEFERRED',*d,flush=True)
out=P/('OPEN38-L9-17.ndjson' if len(pending)+len(deferred)==0 else 'PARTIAL-OPEN38-L9-17.ndjson')
tmp=out.with_suffix('.tmp')
with tmp.open('w') as f:
 for x in sorted(opened,key=lambda q:(q['leaf'],q['global_shape'],q['m'])):f.write(json.dumps(x,separators=(',',':'))+'\n')
tmp.replace(out)
if not pending and not deferred:
 assert sum(T.values())==47151893896
 assert sum(x[2] for x in D.values())==47151893896
 print('EXACT HOST38 WIDTH6 PREFIX, LEAVES9-17')
