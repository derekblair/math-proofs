#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
python3 domains.py > DOMAIN_OFFSET2.replay
cmp DOMAIN_OFFSET2.replay DOMAIN_OFFSET2.txt
python3 local_cap.py < DOMAIN_OFFSET2.replay > CAP_OFFSET2.replay
cmp CAP_OFFSET2.replay CAP_OFFSET2.txt
c++ -O3 -Wall -Wextra -Werror -std=c++20 support_local.cpp -o support_local
./support_local < CAP_OFFSET2.replay > SUPPORT_OFFSET2.replay
cmp SUPPORT_OFFSET2.replay SUPPORT_OFFSET2.txt
python3 budget.py
python3 controls.py
workers=${1:-1}
if (( workers == 1 )); then
  python3 cover4rings_fast.py < SUPPORT_OFFSET2.replay | tee COVER_2PLUS1.replay
else
  rm -rf temp-shards
  mkdir temp-shards
  split --numeric-suffixes=0 -n "l/$workers" SUPPORT_OFFSET2.replay temp-shards/dom.
  pids=()
  for f in temp-shards/dom.*; do
    python3 cover4rings_fast.py < "$f" > "$f.log" &
    pids+=("$!")
  done
  for pid in "${pids[@]}"; do wait "$pid"; done
  cat temp-shards/dom.*.log | tee COVER_2PLUS1.replay
fi
cmp COVER_2PLUS1.replay COVER_2PLUS1.log
python3 - <<'PY'
from pathlib import Path
from ast import literal_eval
prefix='COVER_2PLUS1'
rows=Path(prefix+'.replay').read_text().splitlines()
expected=[tuple(map(int,r.split()[:4])) for r in Path('SUPPORT_OFFSET2.replay').read_text().splitlines()]
assert len(expected)==len(rows)==402 and all(x.split()[-2]=='False' for x in rows)
assert [literal_eval(x.rsplit(' ',2)[0]) for x in rows]==expected
print('Support domains:',len(rows),'number of exact cover states:',sum(int(x.split()[-1]) for x in rows),'none survived')
PY
