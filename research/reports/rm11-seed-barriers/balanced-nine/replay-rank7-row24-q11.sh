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
python3 "$src/rank7-affine-support-bound.py" generic-24.cfg regenerated-bound.tsv
cmp regenerated-bound.tsv "$src/rank7-affine-bound-24.tsv"
g++ -O3 -std=c++20 "$src/rank7-generic-projection-three-deep.cpp" -o deep
if [[ "$mode" == full ]];then
 g++ -O3 -std=c++20 "$src/rank7-generic-projection-distance-tight-anchor.cpp" -o tight
 g++ -O3 -std=c++20 "$src/rank7-generic-projection-distance-join.cpp" -o distance
fi
python3 -u - "$src" "$mode" <<'PY'
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess,sys,os
src=Path(sys.argv[1]);mode=sys.argv[2]
c=Path('generic-24-q11.cases').read_text().splitlines()
raw=(src/'row24-q11-ledger.tsv').read_text().splitlines()
assert len(c)==len(set(c))==len(raw)==909
A={tuple(map(int,r.split()[:2])) for r in Path('regenerated-bound.tsv').read_text().splitlines()}
counts=Counter();jobs=[]
for i,r in enumerate(c):
 a=raw[i].split()
 assert a[:10]==[str(i),*r.split()] and len(a)==11
 m=a[10];assert m in ('A','D','T','E') and (m=='A')==((11,i) in A)
 counts[m]+=1
 if m=='E' or m!='A' and mode=='full':jobs.append((r,{'E':'deep','T':'tight','D':'distance'}[m]))
assert counts=={'A':420,'D':453,'T':32,'E':4}
def run(job):
 s,p=job
 a,b=subprocess.check_output(['./'+p,'generic-24.cfg',*s.split()],text=True).strip().splitlines()
 t=b.split()
 assert a=='phase-test 0 shared-parity 0 full 0' and [t[1],*t[3:7],*t[8:12]]==s.split(),(job,a,b)
with ThreadPoolExecutor(max_workers=int(os.environ.get('RANK7_WORKERS','2'))) as pool:
 list(pool.map(run,jobs))
print('VERIFIED 909 profiles accounted for;',len(jobs),'fresh exact solver runs')
PY
