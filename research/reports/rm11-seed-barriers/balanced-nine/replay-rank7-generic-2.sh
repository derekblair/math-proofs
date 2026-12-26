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
g++ -O3 -std=c++20 "$src/rank7-generic-2-q21-late.cpp" -o ./late
python3 "$src/rank7-generic-configure.py" 2 --plane 1 8
cmp generic-2.cfg "$src/generic-2.cfg"
cmp generic-2.json "$src/generic-2.json"
python3 "$src/rank7-generic-profile-sweep.py" generic-2
./late generic-2.cfg | tee late.log
grep -Fxq 'clean masks 192; unsigned masks 96; phase trials 384; matches 0' late.log
if [[ "$mode" == full ]];then
 g++ -O3 -std=c++20 "$src/rank7-generic-projection-solver.cpp" -o ./solver
fi
python3 -u - "$src" "$mode" <<'PY'
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import os,subprocess,sys
src=Path(sys.argv[1]);mode=sys.argv[2]
raw=sum((f.read_text().splitlines() for f in sorted(src.glob('generic-2-records-*.tsv'))),[])
cases=[];n=0
for q in range(6,22):
 rows=Path(f'generic-2-q{q}.cases').read_text().splitlines()
 assert len(rows)==len(set(rows))
 for i,s in enumerate(rows):
    if (q,i)==(21,3):continue
    t=raw[len(cases)].split()
    assert t[:9]==s.split() and len(t)==12 and t[10:]==['0','0']
    n+=int(t[9]);cases.append(s)
assert (len(raw),len(cases),n)==(2007,2007,10224)
print('RECORDED orbit 2: 2007 generic profiles; 10224 phase trials')
if mode=='full':
 def run(r):
    a,b=subprocess.check_output(['./solver','generic-2.cfg',*r.split()],text=True).strip().splitlines()
    assert a.split()[2:]==['shared-parity','0','full','0'],a
    t=b.split();assert [t[1],*t[3:7],*t[8:12]]==r.split()
 with ThreadPoolExecutor(max_workers=int(os.environ.get('RANK7_WORKERS','3'))) as p:
    for _ in p.map(run,cases):pass
 print('COMPLETE: freshly reran all 2007 generic profiles and one special check')
PY
