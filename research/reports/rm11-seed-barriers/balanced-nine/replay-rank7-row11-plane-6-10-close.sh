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
python3 "$src/rank7-generic-configure.py" 11 --plane 6 10
cmp generic-11.cfg "$src/row11-plane-6-10.cfg"
cmp generic-11.json "$src/row11-plane-6-10.json"
python3 "$src/rank7-generic-profile-sweep.py" generic-11
python3 "$src/rank7-affine-support-bound.py" generic-11.cfg bound.tsv
cmp bound.tsv "$src/rank7-affine-bound-11-plane-6-10.tsv"
python3 -u - "$src" "$mode" <<'PY'
from collections import Counter
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import os,sys,subprocess
src=Path(sys.argv[1]);mode=sys.argv[2]
os.environ.pop("RANK7_BANK_CACHE_DIR",None)
os.environ.pop("RANK7_ROW11_ALT_WARM",None)
os.environ.pop("RANK7_CHUNK",None)
A={tuple(map(int,l.split()[:2])) for l in Path('bound.tsv').read_text().splitlines()}
raw=sum((f.read_text().splitlines() for f in sorted(src.glob('row11-plane-6-10-close-ledger-*.tsv'))),[])
srcNames={'K':'row11-plane-6-10','J':'row11-plane-6-10-anchors','D':'row11-plane-6-10-deferred'}
report=[];offset=0;jobs=[]
for q,n in [(14,944),(16,500),(17,504),(18,319),(19,137),(20,48)]:
 rows=Path(f'generic-11-q{q}.cases').read_text().splitlines(); assert len(rows)==len(set(rows))==n
 C=Counter();T=P=0
 for i,r in enumerate(rows):
  v=raw[offset+i].split(); assert v[:10]==[str(i),*r.split()] and len(v)==14
  t,o,x,y=v[10:];x=int(x);y=int(y);T+=x;P+=y;assert 0<=y<=x and (t!="A" or x==0)
  assert t in ('A',*srcNames) and (t=='A')==((q,i) in A)
  assert (sorted(o)==list('0123')) if t in ('K','J','D') else o=='0000'
  if t!='A' and (mode=='full' or mode=='verify' and ((q,i) in {(14,0),(16,0),(17,250),(18,0),(19,129),(20,46)} or t not in C)):jobs.append((r,t,o))
  C[t]+=1
 offset+=n
 report.append(f'{q} '+(','.join(f'{t}:{n}' for t,n in sorted(C.items())) or '-')+f' {T} {P}')
assert offset==len(raw)==2452
assert (src/'row11-plane-6-10-close-counts.log').read_text().splitlines()==report
for t in sorted({r[1] for r in jobs}):
 subprocess.run(['g++','-O3','-std=c++20','-mpopcnt',str(src/f'rank7-generic-projection-{srcNames[t]}.cpp'),'-o',t],check=True)
def run(j):
 r,t,o=j;a,b=subprocess.check_output(['./'+t,'generic-11.cfg',*r.split(),*([o] if t in ('K','J','D') else [])],text=True).splitlines()
 v=b.split()
 assert ('empty-anchor' in v and v[-1]==o[0] and a=='phase-test 0 shared-parity 0 full 0') or ('order' in v and v[v.index('order')+1]==o)
 assert r.split()==[v[1],*v[3:7],*v[8:12]] and a.endswith(' full 0')
with ThreadPoolExecutor(max_workers=int(os.environ.get('RANK7_WORKERS','2'))) as p:list(p.map(run,jobs))
print('VERIFIED 2452 indexed profiles; fresh solver runs:',len(jobs))
PY
