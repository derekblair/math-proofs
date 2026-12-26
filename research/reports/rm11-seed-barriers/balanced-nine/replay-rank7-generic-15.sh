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
python3 "$src/rank7-generic-configure.py" 15 --plane 1 14
cmp generic-15.cfg "$src/generic-15.cfg"
cmp generic-15.json "$src/generic-15.json"
python3 "$src/rank7-generic-profile-sweep.py" generic-15
for exe in late-anchor two-cheap lift-orbit; do
 g++ -O3 -std=c++20 "$src/rank7-generic-projection-$exe.cpp" -o "$exe"
done
if [[ "$mode" == full ]]; then
 g++ -O3 -std=c++20 "$src/rank7-generic-projection-solver.cpp" -o solver
fi
python3 -u - "$src" "$mode" <<'PY'
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import os,subprocess,sys
src=Path(sys.argv[1]);mode=sys.argv[2]
rows=sum((p.read_text().splitlines() for p in sorted(src.glob('generic-15-records-*.tsv'))),[])
late={(17,619),(18,188),(19,221),(20,8)}
lift=(19,229)
c=t=hits=0; jobs=[]
for q in range(6,22):
 cases=Path(f'generic-15-q{q}.cases').read_text().splitlines()
 assert len(cases)==len(set(cases))
 for i,r in enumerate(cases):
  k=(q,i); label='L' if k in late else 'G'
  row=rows[c].split()
  assert row[:10]==[*r.split(),label] and len(row)==13
  n,p,f=map(int,row[10:])
  assert p==(4 if k==lift else 0) and f==0
  c+=1;t+=n;hits+=p
  if k in late: jobs.extend([(r,n,p,'late-anchor'),(r,n,p,'two-cheap')])
  elif k==lift: jobs.append((r,n,p,'lift-orbit'))
  elif mode=='full': jobs.append((r,n,p,'solver'))
assert (c,len(rows),t,hits)==(5808,5808,41695,4)
print(f'RECORDED row 15: {c} profiles; {t} final-phase trials; {hits} projected matches')
def run(j):
 r,n,p,exe=j
 v=subprocess.check_output(['./'+exe,'generic-15.cfg',*r.split()],text=True)
 x,y=v.splitlines();a=y.split()
 assert x==f'phase-test {n} shared-parity {p} full 0',v
 assert [a[1],*a[3:7],*a[8:12]]==r.split(),v
 if exe=='lift-orbit': assert '15 19 229 '+v==(src/'generic-15-lift.log').read_text()
with ThreadPoolExecutor(max_workers=int(os.environ.get('RANK7_WORKERS','3'))) as pool:
 list(pool.map(run,jobs))
print(f'VERIFIED row 15: {len(jobs)} fresh solver runs; no full physical survivor')
PY
