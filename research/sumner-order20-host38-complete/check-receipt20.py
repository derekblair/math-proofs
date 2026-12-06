#!/usr/bin/env python3
"""Independent aggregate and partition arithmetic on the sealed finite receipts."""
import hashlib,json,ast
from collections import Counter,defaultdict
from pathlib import Path
P=Path(__file__).resolve().parent
R=P/'receipts'
S=P/'full20-source'
models={'3':2,'4':4,'5':17,'6':108}
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
source=sha(S/'SOURCE.sha256')
c={int(l):(int(u),int(a),int(f),int(i)) for l,u,a,f,i in
   (z.split() for z in (S/'CENSUS20.log').read_text().splitlines() if not z.startswith('TOTAL'))}
g={int(l):(int(u),int(m)) for l,u,m,*_ in
   (z.split() for z in (S/'CENSUS20-GROUPED.log').read_text().splitlines() if not z.startswith('TOTAL'))}
r=defaultdict(list)
for row in (R/'SHARDS.tsv').read_text().splitlines():
    l,a,b,n,s=row.split()
    r[int(l)].append((int(a),int(b),int(n),s))
tot=Counter(); open_ranges=Counter(); repairs=0
for l in range(9,18):
    M=list(map(json.loads,(R/f'L{l}-manifests.ndjson').read_text().splitlines()))
    assert len(r[l])==len(M)
    a0=0; mass=0
    for (a,b,n,s),x in sorted(zip(r[l],M), key=lambda q:q[0][0]):
        assert 0<=a==a0<b<=a+1024
        a0=b;mass+=n
        assert tuple(x[k] for k in ('leaf','start','stop','grouped_mass','shape_path','actual_host','tree','status','source_manifest_sha256'))==(l,a,b,n,s,38,20,'PREFIX-VERIFIED',source)
        assert x['coarse'][0:2]==[b-a,n] and sum(x['coarse'][2:])==n
        for col,p in (('score','raw'),('hall','score'),('enhanced','hall')):
            assert x[col][0]==x['streams'][p][1] and sum(x[col][1:4])==x[col][0]
        assert x['coarse'][-1]==x['score'][0] and x['score'][3]==x['hall'][0] and x['hall'][3]==x['enhanced'][0]
        t=x['adaptive']; A=t['acc']; assert t['target']==38 and t['raw']==x['enhanced'][3]
        assert sum(v for v,w in A.values())+t['open']==t['distinct']<=t['raw']
        assert sum(w for v,w in A.values())==t['checked']
        assert all(w==models[h]*v for h,(v,w) in A.items())
        if 'refinement' in x:
            repairs+=1
            rr=R/f'L{l}-{a}-repair-partition.json'; Q=json.loads(rr.read_text())
            assert sha(rr)==x['artifacts_sha256'][x['refinement']['interval_partition']]
            (z,k),(kk,w)=Q['ranges']
            assert 0==z<k==kk<w==b-a
            assert sum(Q['groups'].values())==Q['count']==t['raw']>25000
            O=R/f'L{l}-{a}-repair-original-deferred-manifest.json'
            assert sha(O)==x['artifacts_sha256'][x['refinement']['original_defer']]
            old=json.loads(O.read_text())
            assert old['status']=='DEFERRED' and old['streams']==x['streams'] and old['enhanced']==x['enhanced']
            child=[]
            for i in range(2):
                q=R/f'L{l}-{a}-repair-{i}.log'
                assert sha(q)==x['artifacts_sha256'][f'RESOLVED-WIDTH6/{i}.log']
                u=json.loads(q.read_text()); assert 0<u['raw']==Q['groups'][str(i)]<=25000 and u['target']==38
                assert all(w==models[h]*v for h,(v,w) in u['acc'].items())
                child.append(u)
            assert all(t[k]==sum(u[k] for u in child) for k in ('raw','distinct','checked','open'))
        open_ranges[l,a]=t['open']
        for k,v in dict(shards=1,shapes=b-a,labels=n,raw=x['coarse'][-1],
            after_score=x['score'][3],legacy_hall=x['hall'][3],deadline=x['enhanced'][3],
            unique=t['distinct'],checked=t['checked'],open=t['open']).items():tot[k]+=v
    assert (a0,mass)==g[l] and a0==c[l][0]
f=R/'OPEN38-L9-17.ndjson'
opens=list(map(json.loads,f.read_text().splitlines()))
assert len({(q['leaf'],q['key']) for q in opens})==len(opens)==tot['open']
observed=Counter((q['leaf'],q['start']) for q in opens)
assert all(observed[k]==v for k,v in open_ranges.items()) and observed.keys()<=open_ranges.keys()
cert=[]
for row in (R/'MULTICORE.log').read_text().splitlines():
    if row.startswith('TOTAL'):continue
    l,j,m,d=row.split(maxsplit=3);assert ast.literal_eval(d) is not None
    cert.append((int(l),int(j),int(m)))
assert cert==[(x['leaf'],x['global_shape'],x['m']) for x in opens]
assert not (R/'AFTER-MULTICORE.ndjson').stat().st_size
assert (repairs,tot['shards'],tot['shapes'],tot['labels'])==(3,587,595174,47151893896)
assert sum(c[l][3] for l in range(9,18))==37934278887
assert sum(x[3] for x in c.values())==69677569603
print(dict(tot),'repairs',repairs,'terminal_open',0,'PASS')
