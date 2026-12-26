#!/bin/bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
mode=${1:-verify}
case "$mode" in ledger|verify|full) ;; *) exit 2;; esac
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
cp "$src/rank7-generic-short-catalogue-input.log" rank7-short-orbits.log
g++ -O3 -std=c++20 "$src/rank7-generic-hist.cpp" -o rank7-generic-hist
python3 "$src/rank7-generic-configure.py" 19
cmp generic-19.cfg "$src/row19-outer.cfg"
cmp generic-19.json "$src/row19-outer.json"
python3 "$src/rank7-generic-profile-sweep.py" generic-19
python3 "$src/rank7-affine-support-bound.py" generic-19.cfg bound.tsv
cmp bound.tsv "$src/rank7-affine-bound-19.tsv"

python3 -u - "$src" "$mode" <<'PY'
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import os,sys,subprocess
src=Path(sys.argv[1]); mode=sys.argv[2]
A={tuple(map(int,l.split()[:2])) for l in Path('bound.tsv').read_text().splitlines()}
ledger=(src/'row19-side-ledger.tsv').read_text().splitlines()
total=offset=0; report=[]; jobs=[]
for q,n in [(9,51),(18,95),(19,51)]:
 rows=Path(f'generic-19-q{q}.cases').read_text().splitlines()
 assert len(rows)==len(set(rows))==n
 a=t=p=0
 for i,r in enumerate(rows):
  fields=ledger[offset+i].split()
  assert fields[:10]==[str(i),*r.split()] and len(fields)==13
  m,j,k=fields[10:];j=int(j);k=int(k)
  assert m in ('A','I','O','G') and (m=='A')==((q,i) in A) and 0<=k<=j
  if m=='A':assert j==k==0; a+=1
  elif mode=="full" or (mode=="verify" and m in ("O","G")):jobs.append((r,j,k,m))
  t+=j;p+=k
 report.append(f'{q} {n} {a} {t} {p}');offset+=n
assert len(ledger)==offset==197
assert (src/'row19-side-counts.log').read_text().splitlines()==report
sources={'I':'cut-interval','O':'topology-orbit','G':'phase-cache'}
for t in sorted({j[-1] for j in jobs}):
 subprocess.run(['g++','-O3','-std=c++20','-mpopcnt',str(src/f'rank7-generic-projection-{sources[t]}.cpp'),'-o',t],check=True)
def run(v):
 r,t,p,tag=v
 a,b=subprocess.check_output(['./'+tag,'generic-19.cfg',*r.split()],text=True).splitlines()
 w=b.split();assert r.split()==[w[1],*w[3:7],*w[8:12]] and a==f'phase-test {t} shared-parity {p} full 0'
if jobs:
 with ThreadPoolExecutor(max_workers=int(os.environ.get('RANK7_WORKERS','3'))) as p:list(p.map(run,jobs))
print('VERIFIED 197 indexed profiles; fresh solver runs:',len(jobs))
PY
