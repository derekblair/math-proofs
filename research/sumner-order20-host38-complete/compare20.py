#!/usr/bin/env python3
"""Compare deterministic replay with exact per-shard reference."""
import json,sys,hashlib
from pathlib import Path
D=Path(sys.argv[1]); mode=sys.argv[2]
R=Path(__file__).resolve().parent/'receipts'
keys=('tree','actual_host','leaf','start','stop','grouped_mass','shape_path','shape_sha256',
      'source_manifest_sha256','streams','coarse','score','hall','enhanced','adaptive','status')
n=0
for l in range(9,18):
    for a in map(json.loads,(R/f'L{l}-manifests.ndjson').read_text().splitlines()):
        b=json.loads((D/'runs'/f"L{l}-{a['start']}"/'manifest.json').read_text())
        assert b['solver']==mode
        assert all(a[k]==b[k] for k in keys),(l,a['start'],[(k,a[k],b[k]) for k in keys if a[k]!=b[k]])
        for k,v in a['artifacts_sha256'].items():
            if k.endswith(('.time','original-deferred-manifest.json')) or (mode=='cold' and k.endswith(('.open','open.ndjson'))): continue
            assert b['artifacts_sha256'][k]==v,(l,a['start'],k)
        n+=1
assert n==587
def roster(p):
    return [(x['leaf'],x['start'],x['global_shape'],x['i'],x['m']) for x in map(json.loads,p.read_text().splitlines())]
f='OPEN38-L9-17.ndjson'
assert roster(R/f)==roster(D/f)
if mode=='batch':assert (R/f).read_bytes()==(D/f).read_bytes()
print(n,'exact deterministic manifest/content replays; terminal signed provenance equal')
