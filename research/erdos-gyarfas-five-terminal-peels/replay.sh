#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
python3 controls.py
python3 - <<'PY'
from atlas import records
C,_=records({3,4},{2},6)
assert dict(C)=={(2,2,(0,)):1,(3,3,(1,)):1,(4,4,(2,)):2,(4,5,(3,)):4}
print('Eight mixed trim/full labeled connectors independently regenerated.')
PY
for k in 3 4 5; do
  python3 cover_peel_exact.py "$k" >"REPLAY_$k.log"
  cmp "REPLAY_$k.log" "EXPECTED_$k.log"
done
python3 - <<'PY'
from pathlib import Path
for k,count,states in ((3,25,4283),(4,14,100),(5,9,23)):
    R=Path(f'REPLAY_{k}.log').read_text().splitlines()
    assert len(R)==count and all(r.split()[-2]=='False' for r in R)
    assert sum(int(r.split()[-1]) for r in R)==states
    print(k,'peel profiles:',count,'exact,',states,'states, no survivors')
PY
