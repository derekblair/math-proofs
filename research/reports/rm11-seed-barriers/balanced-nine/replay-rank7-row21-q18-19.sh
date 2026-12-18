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
python3 "$src/rank7-generic-configure.py" 21
cmp generic-21.cfg "$src/row21-low.cfg"
cmp generic-21.json "$src/row21-low.json"
python3 "$src/rank7-generic-profile-sweep.py" generic-21
python3 "$src/rank7-affine-support-bound.py" generic-21.cfg bound.tsv
cmp bound.tsv "$src/rank7-affine-bound-21.tsv"
python3 -u - "$src" "$mode" <<'PY'
from collections import Counter
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import os,sys,subprocess
src=Path(sys.argv[1]);mode=sys.argv[2]
os.environ.pop("RANK7_BANK_CACHE_DIR",None)
A={tuple(map(int,l.split()[:2])) for l in Path('bound.tsv').read_text().splitlines()}
raw=sum((f.read_text().splitlines() for f in sorted(src.glob('row21-q18-19-ledger-*.tsv'))),[])
srcNames={'I':'cut-interval','X':'phase-pair-exact','F':'phase-pair-forced','L':'lazy-bank','B':'persistent-bank','Z':'lazy-bank','T':'translation-bank'}
report=[];offset=0;jobs=[]
for q,n in [(18, 319), (19, 137)]:
 rows=Path(f'generic-21-q{q}.cases').read_text().splitlines(); assert len(rows)==len(set(rows))==n
 C=Counter();T=P=0
 for i,r in enumerate(rows):
  v=raw[offset+i].split(); assert v[:10]==[str(i),*r.split()] and len(v)==14
  t,o,x,y=v[10:];x=int(x);y=int(y);T+=x;P+=y;assert 0<=y<=x and (t!="A" or x==0)
  assert t in ('A',*srcNames) and (t=='A')==((q,i) in A)
  assert (sorted(o)==list('0123')) if t in ('F','Z','T') else o=='0000'
  if t!='A' and (mode=='full' or mode=='verify' and ((q,i) in {(18,113),(18,116),(19,100)})):jobs.append((r,t,o))
  C[t]+=1
 offset+=n
 report.append(f'{q} '+','.join(f'{t}:{n}' for t,n in sorted(C.items()))+f' {T} {P}')
assert offset==len(raw)==456
assert (src/'row21-q18-19-counts.log').read_text().splitlines()==report
for t in sorted({r[1] for r in jobs}):
 subprocess.run(['g++','-O3','-std=c++20','-mpopcnt',str(src/f'rank7-generic-projection-{srcNames[t]}.cpp'),'-o',t],check=True)
def run(j):
 r,t,o=j;a,b=subprocess.check_output(['./'+t,'generic-21.cfg',*r.split(),*([o] if t in ('F','Z','T') else [])],text=True).splitlines()
 v=b.split()
 assert r.split()==[v[1],*v[3:7],*v[8:12]] and a.endswith(' full 0')
with ThreadPoolExecutor(max_workers=int(os.environ.get('RANK7_WORKERS','2'))) as p:list(p.map(run,jobs))
print('VERIFIED 456 indexed profiles; fresh solver runs:',len(jobs))
PY
