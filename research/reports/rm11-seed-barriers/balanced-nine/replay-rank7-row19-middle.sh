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
from collections import Counter
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import os,sys,subprocess
src=Path(sys.argv[1]);mode=sys.argv[2]
A={tuple(map(int,l.split()[:2])) for l in Path('bound.tsv').read_text().splitlines()}
raw=sum((p.read_text().splitlines() for p in sorted(src.glob('row19-middle-ledger-*.tsv'))),[])
sources={'I':'cut-interval','O':'topology-orbit','G':'phase-cache','X':'phase-pair-exact','F':'phase-pair-forced'}
offset=0;report=[];jobs=[]
for q,n in [(11,243),(12,588),(13,728),(14,784),(15,421),(16,211)]:
 rows=Path(f'generic-19-q{q}.cases').read_text().splitlines()
 assert len(rows)==len(set(rows))==n
 t=p=0;c=Counter()
 for i,r in enumerate(rows):
  fields=raw[offset+i].split()
  assert fields[:10]==[str(i),*r.split()] and len(fields)==14
  m,j,k,o=fields[10:];j=int(j);k=int(k)
  assert m in ('A',*sources) and (m=='A')==((q,i) in A) and 0<=k<=j
  assert (sorted(o)==list('0123')) if m=='F' else o=='0000'
  if m=='A': assert j==k==0
  elif mode=='full' or mode=='verify' and m=='F':jobs.append((r,m,o))
  t+=j;p+=k;c[m]+=1
 report.append(f'{q} {n} {t} {p} '+','.join(f'{k}:{v}' for k,v in sorted(c.items())))
 offset+=n
assert len(raw)==offset==2975
assert (src/'row19-middle-counts.log').read_text().splitlines()==report
for m in sorted({j[1] for j in jobs}):
 subprocess.run(['g++','-O3','-std=c++20','-mpopcnt',str(src/f'rank7-generic-projection-{sources[m]}.cpp'),'-o',m],check=True)
def run(v):
 r,m,o=v
 a,b=subprocess.check_output(['./'+m,'generic-19.cfg',*r.split(),*([o] if m=='F' else [])],text=True).splitlines()
 w=b.split()
 assert r.split()==[w[1],*w[3:7],*w[8:12]] and a.endswith(' full 0')
with ThreadPoolExecutor(max_workers=int(os.environ.get('RANK7_WORKERS','2'))) as p:list(p.map(run,jobs))
print('VERIFIED 2975 indexed profiles; fresh solver runs:',len(jobs))
PY
