#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
c++ -O3 -Wall -Wextra -Werror -std=c++20 support2.cpp -o support2
python3 short_domains.py > RAW25.replay
cmp RAW25.replay RAW25.txt
python3 short_controls.py
./support2 < RAW25.replay > SHORT25_ALL.replay
cmp SHORT25_ALL.replay SHORT25_ALL.tsv
awk '$4<=15 { print $1,$2,$3,$4 }' SHORT25_ALL.replay > SHORT25.profiles
awk '$4>15 { print $1,$2,$3,$4 }' SHORT25_ALL.replay >> SHORT25.profiles
python3 cover4non.py < SHORT25.profiles |tee SHORT25.replay
cmp SHORT25.replay SHORT25.log
python3 - <<'PY'
from pathlib import Path
rows=Path('SHORT25.replay').read_text().splitlines()
assert len(rows)==787 and all(x.split()[-2]=='False' for x in rows)
assert sum(int(x.split()[-1]) for x in rows)==17679
print('All nonprogression exact-four longest routes through L25 excluded')
PY
