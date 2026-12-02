#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
python3 verify_structure.py
python3 all125.py
python3 independent_caps.py
python3 exactfive.py
c++ -std=c++20 -O3 -Wall -Wextra -Werror route31.cpp -o route31
while read -r p; do printf '\n'| ./route31 31 30 literal $p|tail -1; done < cap30.txt |tee ham.replay
while read -r p; do printf '0 0\n2 1\n'| ./route31 31 28 literal $p|tail -1; done < cap28.txt |tee near.replay
read -a p < cap25.txt
./route31 31 21 literal "${p[@]}" < skeletons9.txt|tail -1|grep -Fx 'TOTAL skeletons 1121 nodes 195438 seeds 0 hard 0 chord visits 0'
while read -r p; do echo 0 | ./route31 25 23 literal $p|tail -1; done < profiles25.txt |tee five25.replay
while read -r p; do printf '\n'|./route31 31 30 literal $p|tail -1; done < profiles31.txt |tee five31.replay
python3 - <<'PY'
from pathlib import Path
expect={
'ham':[(1,1,1,0,x) for x in (5,7,10,10,13,11,12)],
'near':[(2,n,s,0,s) for n,s in [(147,0),(268,88),(360,112),(374,172)]],
'five25':[(1,11,10,0,10),(1,7,6,0,6)],
'five31':[(1,1,1,0,3),(1,1,1,0,3)]}
for name,M in expect.items():
 rows=Path(name+'.replay').read_text().splitlines()
 actual=[tuple(int(row.split()[i]) for i in (2,4,6,8,11)) for row in rows]
 assert actual==M,(name,actual)
PY
if [ "${1:-}" = --regenerate ]; then
 python3 - <<'PY'
from fast_ir import sparse_classes
from pathlib import Path
rows=[tuple(map(int,row.split())) for row in Path('skeletons9.txt').read_text().splitlines()]
assert len(rows)==len(set(rows))==1121
assert set(rows)==set(sparse_classes(9))
print('Exact 9-outsider atlas regenerates')
PY
fi
echo 'Every N125 unmatched branch excluded'
