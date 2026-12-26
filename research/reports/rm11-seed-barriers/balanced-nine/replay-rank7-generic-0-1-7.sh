#!/bin/bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
mode=${1:-verify}
case "$mode" in verify|full) ;; *) exit 2;; esac
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT
cd "$w"
cp "$src/rank7-generic-short-catalogue-input.log" rank7-short-orbits.log
g++ -O3 -std=c++20 "$src/rank7-generic-hist.cpp" -o ./rank7-generic-hist
g++ -O3 -std=c++20 "$src/rank7-generic-projection-lift-orbit.cpp" -o ./lift
g++ -O3 -std=c++20 "$src/rank7-generic-projection-late-anchor.cpp" -o ./late
g++ -O3 -std=c++20 "$src/rank7-generic-7-q19-late.cpp" -o ./late7
for spec in '0 2 4' '1 1 2' '7 1 16';do
 read -r i l m <<<"$spec"
 python3 "$src/rank7-generic-configure.py" "$i" --plane "$l" "$m"
 cmp "generic-$i.cfg" "$src/generic-$i.cfg"
 cmp "generic-$i.json" "$src/generic-$i.json"
 python3 "$src/rank7-generic-profile-sweep.py" "generic-$i"
done
./late7 generic-7.cfg | tee q19special.log
cmp q19special.log "$src/generic-7-q19-4-late.log"
python3 -u - "$src" "$mode" <<'PY'
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import os,subprocess,sys
src=Path(sys.argv[1]);mode=sys.argv[2]
skip={(7,19,4)}
late={(0,18,152),(0,18,189),(0,19,15),(7,18,17)}
expected={(0,17,244):2,(0,18,37):2,(0,18,260):5,(0,18,261):3,
          (0,19,142):1,(0,19,143):1,(0,20,8):8,(0,20,26):2,
          (7,18,76):1,(7,18,77):3}
seen=set();jobs=[]
for o,ncase,nphase in [(0,2148,21880),(1,2969,19035),(7,1232,66350)]:
 raw=sum((f.read_text().splitlines() for f in sorted(src.glob(f'generic-{o}-records-*.tsv'))),[])
 cnt=tr=0
 for q in range(6,22):
  C=Path(f'generic-{o}-q{q}.cases').read_text().splitlines()
  assert len(C)==len(set(C))
  for i,r in enumerate(C):
   k=(o,q,i)
   if k in skip:continue
   t=raw[cnt].split()
   assert t[:9]==r.split() and len(t)==13
   m=t[9];a,p,f=map(int,t[10:])
   assert (m=='late')==(k in late) and p==expected.get(k,0) and f==0
   if p:seen.add(k)
   if p or m=='late' or mode=='full':jobs.append((o,q,i,r,m,a,p))
   cnt+=1;tr+=a
 assert (cnt,tr,len(raw))==(ncase,nphase,ncase)
 print(f'RECORDED orbit {o}: {cnt} profiles; {tr} phase trials')
assert seen==set(expected)
def run(job):
 o,q,i,r,m,a,p=job
 exe='./late' if m=='late' else './lift'
 v=subprocess.check_output([exe,f'generic-{o}.cfg',*r.split()],text=True).strip().splitlines()
 x,b=v
 assert x==f'phase-test {a} shared-parity {p} full 0',v
 t=b.split();assert [t[1],*t[3:7],*t[8:12]]==r.split(),v
 if p:print('FULL LIFT',o,q,i,x,flush=True)
with ThreadPoolExecutor(max_workers=int(os.environ.get('RANK7_WORKERS','3'))) as pool:
 for _ in pool.map(run,jobs):pass
print('COMPLETE: special joins and all ten full-space lifts verified')
PY
