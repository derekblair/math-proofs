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
python3 "$src/rank7-generic-configure.py" 18
cmp generic-18.cfg "$src/row18-default.cfg"
cmp generic-18.json "$src/row18-default.json"
python3 "$src/rank7-generic-profile-sweep.py" generic-18
python3 "$src/rank7-affine-support-bound.py" generic-18.cfg bound.tsv
cmp bound.tsv "$src/rank7-affine-bound-18.tsv"
python3 -u - "$src" "$mode" <<'PY'
from collections import Counter
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import os,sys,subprocess
src=Path(sys.argv[1]);mode=sys.argv[2]
os.environ.pop("RANK7_BANK_CACHE_DIR",None)
A={tuple(map(int,l.split()[:2])) for l in Path('bound.tsv').read_text().splitlines()}
raw=sum((f.read_text().splitlines() for f in sorted(src.glob('row18-q17-ledger-*.tsv'))),[])
srcNames={'I':'cut-interval','X':'phase-pair-exact','F':'phase-pair-forced','L':'lazy-bank','B':'persistent-bank','Z':'lazy-bank','T':'translation-bank','S':'small-spatial-bank','E':'affine-bank','J':'double-cut','M':'small-bank-limit','W':'wide-affine-bank','H':'eight-site-bank','P':'progressive-phase','N':'nine-site-bank','G':'affine-phase-bank','V':'character-quotient','U':'streamed-quotient'}
report=[];offset=0;jobs=[]
for q,n in [(17, 740)]:
 rows=Path(f'generic-18-q{q}.cases').read_text().splitlines(); assert len(rows)==len(set(rows))==n
 C=Counter();T=P=0
 for i,r in enumerate(rows):
  v=raw[offset+i].split(); assert v[:10]==[str(i),*r.split()] and len(v)==14
  t,o,x,y=v[10:];x=int(x);y=int(y);T+=x;P+=y;assert 0<=y<=x and (t!="A" or x==0)
  assert t in ('A',*srcNames) and (t=='A')==((q,i) in A)
  assert (sorted(o)==list('0123')) if t in ('F','Z','T','S','E','J','M','W','H','P','N','G','V','U') else o=='0000'
  if t!='A' and (mode=='full' or mode=='verify' and ((t not in ('A','L','Z') and C[t]==0) or (q,i) in {(11,424),(12,681),(12,729),(12,745),(18,116),(18,309),(19,9),(19,40),(13,554),(13,598),(13,664),(14,1696),(17,36),(17,65),(17,278),(17,332),(17,351)})):jobs.append((r,t,o))
  C[t]+=1
 offset+=n
 report.append(f'{q} '+','.join(f'{t}:{n}' for t,n in sorted(C.items()))+f' {T} {P}')
assert offset==len(raw)==740
assert (src/'row18-q17-counts.log').read_text().splitlines()==report
for t in sorted({r[1] for r in jobs}):
 subprocess.run(['g++','-O3','-std=c++20','-mpopcnt',str(src/f'rank7-generic-projection-{srcNames[t]}.cpp'),'-o',t],check=True)
def run(j):
 r,t,o=j;a,b=subprocess.check_output(['./'+t,'generic-18.cfg',*r.split(),*([o] if t in ('F','Z','T','S','E','J','M','W','H','P','N','G','V','U') else [])],text=True).splitlines()
 v=b.split()
 assert r.split()==[v[1],*v[3:7],*v[8:12]] and a.endswith(' full 0')
with ThreadPoolExecutor(max_workers=int(os.environ.get('RANK7_WORKERS','2'))) as p:list(p.map(run,jobs))
print('VERIFIED 740 indexed profiles; fresh solver runs:',len(jobs))
PY
