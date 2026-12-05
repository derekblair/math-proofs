#!/bin/bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
mode=${1:-verify}
case "$mode" in verify|full) ;; *) exit 2;; esac
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT
cd "$w"
cp "$src/rank7-generic-short-catalogue-input.log" rank7-short-orbits.log
g++ -O3 -std=c++20 "$src/rank7-generic-hist.cpp" -o ./rank7-generic-hist
g++ -O3 -std=c++20 "$src/rank7-generic-projection-solver.cpp" -o ./solver
g++ -O3 -std=c++20 "$src/rank7-generic-projection-late-anchor.cpp" -o ./late
python3 "$src/rank7-generic-configure.py" 3 --plane 1 8
cmp generic-3.cfg "$src/generic-3.cfg"
cmp generic-3.json "$src/generic-3.json"
python3 "$src/rank7-generic-profile-sweep.py" generic-3
python3 -u - "$src" "$mode" <<'PY'
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess,sys,os
src=Path(sys.argv[1]);mode=sys.argv[2]
raw=sum((f.read_text().splitlines() for f in sorted(src.glob('generic-3-records-*.tsv'))),[])
pending={(18,189),(18,226),(19,15),(21,3)}
physical={(18,150):('12','3'),(19,121):('24','9')}
cfg=Path('generic-3.cfg').read_text().splitlines()
Path('trans.cfg').write_text('\n'.join([*cfg[:3],'1',' '.join(map(str,range(32)))])+'\n')
cnt=tr=0;jobs=[]
for q in range(6,22):
 rows=Path(f'generic-3-q{q}.cases').read_text().splitlines()
 assert len(rows)==len(set(rows))
 for i,r in enumerate(rows):
  t=raw[cnt].split();key=(q,i)
  assert t[:9]==r.split() and len(t)==13
  method=t[9];a,k,f=map(int,t[10:])
  assert (method=='late')==(key in pending)
  assert f==0 and k=={(18,150):3,(19,121):1}.get(key,0)
  cnt+=1;tr+=a
  if key in physical:
   v=subprocess.check_output(['./solver','trans.cfg',*r.split()],text=True).splitlines()
   p,h=physical[key]
   assert v[0]==f'phase-test {p} shared-parity {h} full 0',v
   print(v[0],r)
  if mode=='full' or key in pending:jobs.append((method,r,k))
assert (cnt,tr,len(raw))==(2198,37513,2198)
def run(job):
 method,r,k=job
 exe='./late' if method=='late' else './solver'
 a,b=subprocess.check_output([exe,'generic-3.cfg',*r.split()],text=True).strip().splitlines()
 assert a.split()[2:]==['shared-parity',str(k),'full','0'],a
 t=b.split();assert [t[1],*t[3:7],*t[8:12]]==r.split()
with ThreadPoolExecutor(max_workers=int(os.environ.get('RANK7_WORKERS','3'))) as p:
 for _ in p.map(run,jobs):pass
print('RECORDED orbit 3: 2198 profiles; 37513 phase trials; both physical exceptions replayed')
PY
