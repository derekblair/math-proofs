#!/bin/bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
mode=${1:-verify}
case "$mode" in verify|full) ;; *) exit 2;; esac
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
cp "$src/rank7-generic-short-catalogue-input.log" rank7-short-orbits.log
g++ -O3 -std=c++20 "$src/rank7-generic-hist.cpp" -o rank7-generic-hist
python3 "$src/rank7-generic-configure.py" 24 --plane 1 2
cmp generic-24.cfg "$src/row24-plane-1-2.cfg"
cmp generic-24.json "$src/row24-plane-1-2.json"
python3 "$src/rank7-generic-profile-sweep.py" generic-24
if [[ "$mode" == full ]]; then
g++ -O3 -std=c++20 "$src/rank7-generic-projection-vector-lift.cpp" -o solver
fi
python3 -u - "$src" "$mode" <<'PY'
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import os,subprocess,sys
src=Path(sys.argv[1]);mode=sys.argv[2]
raw=sum((p.read_text().splitlines() for p in sorted(src.glob('row24-plane-1-2-frontier-*.tsv'))),[])
profiles=[]
for q in (6,7,8,9,*range(15,22)):
 r=Path(f'generic-24-q{q}.cases').read_text().splitlines()
 assert len(r)==len(set(r)); profiles+=r
assert len(raw)==len(profiles)==3023
jobs=[];trials=0
for t,r in zip(raw,profiles):
 w=t.split()
 assert len(w)==12 and w[:9]==r.split() and w[-2:]==['0','0']
 n=int(w[9]);trials+=n;jobs.append((r,n))
assert trials==86461
print('RECORDED q=6..9 or 15..21: 3023 profiles; 86461 phase trials; zero matches')
if mode=='full':
 def run(j):
  r,n=j;a,b=subprocess.check_output(['./solver','generic-24.cfg',*r.split()],text=True).strip().splitlines()
  t=b.split()
  assert a==f'phase-test {n} shared-parity 0 full 0' and [t[1],*t[3:7],*t[8:12]]==r.split(),(r,a,b)
 with ThreadPoolExecutor(max_workers=int(os.environ.get('RANK7_WORKERS','2'))) as p:list(p.map(run,jobs))
 print('VERIFIED 3023 fresh phase solver runs')
PY
