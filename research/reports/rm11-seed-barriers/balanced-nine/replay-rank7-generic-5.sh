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
python3 "$src/rank7-generic-configure.py" 5 --plane 1 16
cmp generic-5.cfg "$src/generic-5.cfg"
cmp generic-5.json "$src/generic-5.json"
python3 "$src/rank7-generic-profile-sweep.py" generic-5
for exe in late-lift lift-orbit; do
 g++ -O3 -std=c++20 "$src/rank7-generic-projection-$exe.cpp" -o "$exe"
done
python3 -u - "$src" "$mode" <<'PY'
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import os,subprocess,sys
src=Path(sys.argv[1]);mode=sys.argv[2]
rows=sum((p.read_text().splitlines() for p in sorted(src.glob('generic-5-records-*.tsv'))),[])
lifts=(src/'generic-5-lifts.tsv').read_text().splitlines()
lpos=ncase=trials=hit=nlate=0; jobs=[]
for q in range(6,22):
 cases=Path(f'generic-5-q{q}.cases').read_text().splitlines()
 assert len(cases)==len(set(cases))
 for i,r in enumerate(cases):
  row=rows[ncase].split()
  assert row[:9]==r.split() and len(row)==13
  tag=row[9]; assert tag in ('G','L')
  n,p,f=map(int,row[10:])
  assert n>=p>=f==0
  x=f'phase-test {n} shared-parity {p} full 0'
  if p:
   assert lifts[lpos]==f'{q}-{i}\t{tag}\t{x}'
   lpos+=1
  ncase+=1;trials+=n;hit+=p;nlate+=tag=='L'
  if tag=='L' or p or mode=='full':
   jobs.append((q,i,r,x,'late-lift' if tag=='L' else 'lift-orbit'))
assert (ncase,len(rows),trials,hit,lpos,len(lifts),nlate)==(9559,9559,95432,0,0,0,8)
print(f'RECORDED row 5: {ncase} profiles; {trials} phase trials; {hit} compatible representative phases in {lpos} scopes')
def run(j):
 q,i,r,x,exe=j
 v=subprocess.check_output(['./'+exe,'generic-5.cfg',*r.split()],text=True)
 a,b=v.splitlines();t=b.split()
 assert a==x and [t[1],*t[3:7],*t[8:12]]==r.split(),(q,i,exe,v,x)
with ThreadPoolExecutor(max_workers=int(os.environ.get('RANK7_WORKERS','2'))) as pool:
 list(pool.map(run,jobs))
print(f'VERIFIED row 5: {len(jobs)} fresh solver runs; no full physical survivor')
PY
