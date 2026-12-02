#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
gzip -dc skeletons10.txt.gz > skeletons10.txt
printf "%s  %s\n" cf67fd80aa8aeb76ae7326fed38c0fe01f37895c2845915c7463669e6d86de9c skeletons10.txt | sha256sum -c
gzip -dc skeletons11.txt.gz > skeletons11.txt
printf "%s  %s\n" c7dcde1736987755beb2c7c78f1c619c2640fc29ab50fd02e6e04f428f2a6bcc skeletons11.txt | sha256sum -c
python3 verify_offsets.py
python3 profiles.py |tee profiles.replay
grep '^MAX ' profiles.replay |cut -d ' ' -f2- >maximal.replay
c++ -O3 -std=c++20 -Wall -Wextra -Werror route.cpp -o route
while read -r row; do
 read -a P <<<"$row"
 printf '\n'| ./route 29 28 literal "${P[@]}"|tail -1
 ./route 30 28 literal "${P[@]}" <skeletons1.txt|tail -1
done < maximal.replay |tee length28.replay
python3 - <<'PY'
from pathlib import Path
replay=Path('length28.replay').read_text().splitlines()
seen=[tuple(int(a) for a in [s.split()[i] for i in (2,4,6,8,11)]) for s in replay]
assert seen==[(1,1,1,0,38),(1,190,189,0,355),(1,1,1,0,11),(1,68,67,0,67),(1,1,1,0,19),(1,79,78,0,78)],seen
PY
./route 29 18 partner 7 12 14 16 <skeletons10.txt|tail -1|grep -Fx 'TOTAL skeletons 3990 nodes 121667 seeds 0 hard 0 chord visits 0'
./route 29 21 partner 4 6 15 <skeletons7.txt|tail -1|grep -Fx 'TOTAL skeletons 117 nodes 29595 seeds 0 hard 0 chord visits 0'
./route 30 18 partner 7 12 14 16 <skeletons11.txt|tail -1|grep -Fx 'TOTAL skeletons 15362 nodes 471858 seeds 0 hard 0 chord visits 0'
./route 30 21 partner 4 6 15 <skeletons8.txt|tail -1|grep -Fx 'TOTAL skeletons 340 nodes 95552 seeds 0 hard 0 chord visits 0'
if [ "${1:-}" = --regenerate ]; then
 python3 - <<'PY'
from fast_ir import sparse_classes
for k in (1,7,8,10,11):
 rows=[tuple(map(int,s.split())) for s in open(f'skeletons{k}.txt')]
 assert len(rows)==len(set(rows))
 assert set(rows)==set(sparse_classes(k)),k
print('Every canonical skeleton file regenerates exactly')
PY
 python3 connected_control.py
fi
echo 'Excluded all unmatched disconnected exteriors with both component orders at most 30'
