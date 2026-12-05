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
python3 "$src/rank7-generic-configure.py" 14 --plane 6 10
cmp generic-14.cfg "$src/generic-14.cfg"
cmp generic-14.json "$src/generic-14.json"
python3 "$src/rank7-generic-profile-sweep.py" generic-14
for exe in late-lift two-cheap pair-first-lift lift-orbit; do
 if [[ "$exe" == pair-first-lift && ! -s "$src/rank7-generic-projection-$exe.cpp" ]]; then continue; fi
 g++ -O3 -std=c++20 "$src/rank7-generic-projection-$exe.cpp" -o "$exe"
done
python3 -u - "$src" "$mode" <<'PY'
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import os,subprocess,sys
src=Path(sys.argv[1]);mode=sys.argv[2]
rows=sum((p.read_text().splitlines() for p in sorted(src.glob('generic-14-records-*.tsv'))),[])
lifts=(src/'generic-14-lifts.tsv').read_text().splitlines()
lpos=ncase=trials=hit=0; jobs=[]
for q in range(6,22):
 cases=Path(f'generic-14-q{q}.cases').read_text().splitlines()
 assert len(cases)==len(set(cases))
 for i,r in enumerate(cases):
  row=rows[ncase].split()
  assert row[:9]==r.split() and len(row)==13
  tag=row[9]; assert tag in 'GLPC' and len(tag)==1
  n,p,f=map(int,row[10:])
  assert min(n,p)>=0 and f==0 and (tag!='C' or not p)
  x=f'phase-test {n} shared-parity {p} full 0'
  if p:
   assert lifts[lpos]==f'{q}-{i}\t{tag}\t{x}'
   lpos+=1
  ncase+=1;trials+=n;hit+=p
  if tag!='G' or p or mode=='full':
   exe={'G':'lift-orbit','P':'pair-first-lift','L':'late-lift','C':'two-cheap'}[tag]
   if (q,i) in {(18,89),(20,42)}: exe='late-lift'
   jobs.append((q,i,r,x,exe))
assert ncase==4878==len(rows) and lpos==len(lifts)
print(f'RECORDED row 14: {ncase} profiles; {trials} phase trials; {hit} compatible representative phases in {lpos} scopes')
def run(j):
 q,i,r,x,exe=j
 v=subprocess.check_output(['./'+exe,'generic-14.cfg',*r.split()],text=True)
 a,b=v.splitlines();t=b.split()
 assert a==x and [t[1],*t[3:7],*t[8:12]]==r.split(),(q,i,exe,v,x)
with ThreadPoolExecutor(max_workers=int(os.environ.get('RANK7_WORKERS','3'))) as pool:
 list(pool.map(run,jobs))
print(f'VERIFIED row 14: {len(jobs)} fresh solver runs; no full physical survivor')
PY
