#!/bin/bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
g++ -O3 -std=c++20 "$src/rank7-u104-low-cost-histogram.cpp" -o ./hist
g++ -O3 -std=c++20 "$src/rank7-u104-projection-signed.cpp" -o ./lift
./hist >hist.log
python3 "$src/rank7-u104-projection-profiles.py" >profiles.log
python3 -u - <<'PY'
import subprocess,os
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
sets=[]
for row in Path('hist.log').read_text().splitlines():
    t=row.split(); assert t[0]=='cost'
    sets.append({int(x.split(':')[0]) for x in t[2:]})
assert sets==[{21},{17,20,23,26},{13,16,19,22,25,28},
              {12,15,18,21,24,27,30},{11,14,17,20,23,26,29}]
cases=Path('q18-u104-explore.txt').read_text().splitlines()
assert len(cases)==36
def test(row):
    out=subprocess.check_output(['./lift',*row.split()],text=True)
    p,w=out.splitlines();t=p.split()
    assert t[0]=='phase-test' and t[2:]==['shared-parity','0','full','0'],out
    k=w.split()
    assert k[0]=='q' and int(k[k.index('topology')+1])>0
    return out,int(t[1])
with ThreadPoolExecutor(max_workers=int(os.environ.get('U104_WORKERS','4'))) as p:
    total=0
    for out,n in p.map(test,cases):
        print(out,end='')
        total+=n
assert total==326400,total
print('COMPLETE: 36 cost profiles, 326400 exact phase tests, zero singleton-compatible signings')
PY
