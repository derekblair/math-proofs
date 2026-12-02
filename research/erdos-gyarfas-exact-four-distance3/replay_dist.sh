#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
c++ -O3 -Wall -Wextra -Werror -std=c++20 support_local.cpp -o support_local
python3 dist_domains.py > DIST2_RAW.replay
cmp DIST2_RAW.replay DIST2_RAW.txt
python3 local_cap.py < DIST2_RAW.replay > DIST2_CAP.replay
cmp DIST2_CAP.replay DIST2_CAP.txt
./support_local < DIST2_CAP.replay > DIST2.replay
cmp DIST2.replay DIST2.txt
python3 controls_ap.py
python3 - <<'PY'
from cover4distance2 import catalog
assert any(i.V==(0,3,7) and i.W==(1,2,1) and (0,7) in i.K for i in catalog((2,5,6,7),[]))
print('Explicit common-neighbor star survives representative enumeration')
PY
python3 cover4distance2.py < DIST2.replay | tee DIST2.replay.log
cmp DIST2.replay.log DIST2.log
python3 - <<'PY'
from pathlib import Path
rows=Path('DIST2.replay.log').read_text().splitlines()
assert len(rows)==136 and all(x.split()[-2]=='False' for x in rows)
assert sum(int(x.split()[-1]) for x in rows)==376
print('136 distance-two nonprogression profiles, 376 exact rooted cover states, none survives')
PY
