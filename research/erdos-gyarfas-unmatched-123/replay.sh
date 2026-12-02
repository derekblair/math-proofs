#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
python3 verify_offsets.py
python3 max_profiles.py
c++ -O3 -std=c++20 -Wall -Wextra -Werror hamilton.cpp -o hamilton
c++ -O3 -std=c++20 -Wall -Wextra -Werror nonham.cpp -o nonham
./hamilton <maximalB.txt |tee hamilton.replay
python3 - <<'PY'
from pathlib import Path
data=Path('hamilton.replay').read_text().splitlines()
assert len(data)==3
assert sorted(int(s.split('visits=')[1].split()[0]) for s in data)==[11,19,38]
assert all(s.endswith('found=0') for s in data)
PY
./nonham 21 4 6 15 <skeletons7.txt |tail -1 |tee b29.replay
grep -Fx 'TOTAL skeletons 117 nodes 28480 seeds 0 hard 0 chord visits 0' b29.replay
./nonham 18 7 12 14 16 <skeletons10.txt |tail -1 |tee a29.replay
grep -Fx 'TOTAL skeletons 3990 nodes 96199 seeds 0 hard 0 chord visits 0' a29.replay
if [ "${1:-}" = --regenerate ]; then
python3 - <<'PY'
from canonical_ir import canonical
from fast_ir import sparse_classes
for n,c in [(7,117),(10,3990)]:
    rows=[tuple(map(int,s.split())) for s in open(f'skeletons{n}.txt')]
    a=set(map(canonical,rows))
    assert len(a)==len(rows)==c
    g=sparse_classes(n)
    assert a==set(g)
    with open(f'IR{n}.txt','w') as f:
        for r in g: print(*r,file=f)
PY
./nonham 21 4 6 15 <IR7.txt |tail -1 |grep -Fx 'TOTAL skeletons 117 nodes 29595 seeds 0 hard 0 chord visits 0'
./nonham 18 7 12 14 16 <IR10.txt |tail -1 |grep -Fx 'TOTAL skeletons 3990 nodes 121667 seeds 0 hard 0 chord visits 0'
fi
printf '%s\n' 'All three order-121 unmatched branches excluded'
