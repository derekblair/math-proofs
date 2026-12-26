#!/bin/bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
mode=${1:-verify}
case "$mode" in verify|full|ledger) ;; *) exit 2;; esac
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
python3 -u - "$src" "$mode" <<'PY'
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess,sys,os
src=Path(sys.argv[1]);mode=sys.argv[2]
paths={'D':'distance-join','E':'three-deep','T':'distance-tight-anchor',
       'H':'three-join','M':'measured-bank','O':'distance-order',
       'W':'distance-wide-join','C':'canonical-cache','I':'cut-interval'}
special={(13,645),(12,180),(12,206),(12,210),(12,346),(12,410),(12,943),(12,1334),
         (13,5),(13,76),(14,43),(14,497),(14,568),(14,639),(14,742),(14,857),(14,966)}
expected={12:1462,13:1487,14:1336}
raw=sum((p.read_text().splitlines() for p in sorted(src.glob('row24-q12-14-ledger-*.tsv'))),[])
assert len(raw)==sum(expected.values())==4285
aff={tuple(map(int,l.split()[:2])) for l in Path('regenerated-bound.tsv').read_text().splitlines()}
jobs=[];offset=0;stats=[]
for q,num in expected.items():
 c=Path(f'generic-24-q{q}.cases').read_text().splitlines()
 assert len(c)==len(set(c))==num
 counts=Counter();trials=0
 for i,r in enumerate(c):
  row=raw[offset+i].split(); assert row[:10]==[str(i),*r.split()] and len(row)==12
  tag,n=row[10:]; n=int(n); assert (tag=='A')==((q,i) in aff)
  assert tag in ('A',*paths) and n>=0 and (tag!='A' or n==0)
  trials+=n; counts[tag]+=1
  if tag!='A' and (mode=='full' or mode=='verify' and ((q,i) in special or n>0)):
   jobs.append((r,tag,n))
 offset+=num
 stats.append(f'{q} {num} {trials} '+','.join(f'{k}:{v}' for k,v in sorted(counts.items())))
assert (src/'row24-q12-14-terminal.log').read_text().splitlines() == stats
for which in sorted({t for _,t,_ in jobs}):
 subprocess.run(['g++','-O3','-std=c++20','-mpopcnt',str(src/f'rank7-generic-projection-{paths[which]}.cpp'),'-o',which],check=True)
def run(job):
 r,tag,n=job
 a,b=subprocess.check_output(['./'+tag,'generic-24.cfg',*r.split()],text=True).strip().splitlines()
 t=b.split()
 assert a==f'phase-test {n} shared-parity 0 full 0' and [t[1],*t[3:7],*t[8:12]]==r.split(),(job,a,b)
with ThreadPoolExecutor(max_workers=int(os.environ.get('RANK7_WORKERS','3'))) as p:list(p.map(run,jobs))
print('VERIFIED 4285 profiles accounted for;',len(jobs),'fresh exact solver runs')
PY
