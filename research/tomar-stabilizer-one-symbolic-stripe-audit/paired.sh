#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export TOMAR_FAST_GRIDS=1 TOMAR_FAST_LITERAL=1 EMIT_COMPARISON=1
{ time node symbolic-size1/packet-pilot.js 32 > symbolic-size1/PACKET-PILOT.log; } 2> symbolic-size1/STRIPES.time
for m in all residual; do
 export TOMAR_MANIFEST="symbolic-size1/$m.manifest"
 { time node run.js 0 1 > "symbolic-size1/$m.log" 2> "symbolic-size1/$m.cpu"; } 2> "symbolic-size1/$m.time"
done
python3 - <<'PY' > symbolic-size1/PAIRED.log
import json,hashlib
from pathlib import Path
p=Path('symbolic-size1')
def read(m):
    st=[json.loads(x) for x in (p/f'{m}.log').read_text().splitlines()]
    q=[json.loads(x) for x in (p/f'{m}.manifest').read_text().splitlines()]
    assert [x['id'] for x in st]==[x['id'] for x in q]
    return {x['id']:x for x in st}
a,b=read('all'),read('residual')
assert set(b) <= set(a) and all(a[k]==v for k,v in b.items())
removed=[a[k] for k in a if k not in b]
assert all(x.get('pre') or x['ext']==0 for x in removed)
def sha(f):return hashlib.sha256((p/f).read_bytes()).hexdigest()
for m in ['all','residual']:
    print(m,len(a) if m=='all' else len(b),sha(f'{m}.manifest'),sha(f'{m}.log'))
    print(json.loads((p/f'{m}.cpu').read_text())['usage'])
    print((p/f'{m}.time').read_text().strip())
print('removed',len(removed),'projected',sum('pre' in x for x in removed))
print((p/'STRIPES.time').read_text().strip())
PY
