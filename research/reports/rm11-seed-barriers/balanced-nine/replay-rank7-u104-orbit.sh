#!/bin/bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
for pair in 'hist low-cost-histogram' 'q18 projection-signed' 'stream projection-stream' 'sym projection-symmetry'; do
  read -r exe input <<<"$pair"
  g++ -O3 -std=c++20 "$src/rank7-u104-$input.cpp" -o "./$exe"
done
./hist >hist.log
python3 "$src/rank7-u104-projection-profiles.py" >profiles.log
python3 "$src/verify-rank7-u104-recorded.py" "$src/rank7-u104-recorded-171-scopes.log"
python3 -u - <<'PY'
import subprocess,os
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
def test(row):
    q,*_=map(int,row.split())
    if q==18 or row=='17 15 15 15 15 3 3 3 3':
        exe='./q18'
    elif row=='16 15 15 12 12 3 3 3 3':
        exe='./sym'
    else:
        exe='./stream'
    out=subprocess.check_output([exe,*row.split()],text=True)
    p,w=out.splitlines();t=p.split()
    assert t[0]=='phase-test' and t[2:]==['shared-parity','0','full','0'],out
    k=w.split()
    assert k[0]=='q' and int(k[k.index('topology')+1])>0
    return out,int(t[1])
total=0
with ThreadPoolExecutor(max_workers=int(os.environ.get('U104_WORKERS','5'))) as p:
    for q in range(18,11,-1):
        cases=Path(f'q{q}-u104-explore.txt').read_text().splitlines()
        for out,n in p.map(test,cases):
            print(out,end='')
            total+=n
        print(f'q={q} COMPLETE: {len(cases)} profiles')
assert total==336896,total
print('COMPLETE: 171 exact cost profiles, 336896 phase tests, no singleton-compatible signing')
PY
