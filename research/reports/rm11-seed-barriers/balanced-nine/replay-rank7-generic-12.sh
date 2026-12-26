#!/bin/bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
mode=${1:-verify}
case "$mode" in verify|full) ;; *) exit 2;; esac
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
cp "$src/rank7-generic-short-catalogue-input.log" rank7-short-orbits.log
g++ -O3 -std=c++20 "$src/rank7-generic-hist.cpp" -o ./rank7-generic-hist
python3 "$src/rank7-generic-configure.py" 12 --plane 6 10
cmp generic-12.cfg "$src/generic-12.cfg"
cmp generic-12.json "$src/generic-12.json"
python3 "$src/rank7-generic-profile-sweep.py" generic-12
if [[ "$mode" == full ]];then
 g++ -O3 -std=c++20 "$src/rank7-generic-projection-solver.cpp" -o ./solver
fi
python3 -u - "$src" "$mode" <<'PY'
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import os,subprocess,sys
src=Path(sys.argv[1]);mode=sys.argv[2]
raw=sum((f.read_text().splitlines() for f in sorted(src.glob('generic-12-records-*.tsv'))),[])
jobs=[];trials=0
for q in range(6,22):
 rows=Path(f'generic-12-q{q}.cases').read_text().splitlines()
 assert len(set(rows))==len(rows)
 for r in rows:
  t=raw[len(jobs)].split()
  assert len(t)==12 and t[:9]==r.split() and t[10:]==['0','0']
  trials+=int(t[9]);jobs.append(r)
assert (len(raw),len(jobs),trials)==(1214,1214,21394)
print('RECORDED orbit 12: 1214 profiles; 21394 phase trials; no compatible signing')
if mode=='full':
 def run(r):
  a,b=subprocess.check_output(['./solver','generic-12.cfg',*r.split()],text=True).strip().splitlines()
  assert a.split()[2:]==['shared-parity','0','full','0'],a
  t=b.split();assert [t[1],*t[3:7],*t[8:12]]==r.split(),b
 with ThreadPoolExecutor(max_workers=int(os.environ.get('RANK7_WORKERS','3'))) as p:
  for _ in p.map(run,jobs):pass
 print('COMPLETE: freshly reran all 1214 profiles')
PY
