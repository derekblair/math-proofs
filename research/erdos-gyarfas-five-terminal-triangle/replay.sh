#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
c++ -O3 -Wall -Wextra -Werror -std=c++20 -shared -fPIC path_backend5.cpp -o path_backend5.so
python3 domains.py >DOMAIN_REPLAY.txt
cmp DOMAIN_REPLAY.txt EXACT_TRIANGLE.txt
mkdir -p shards
split -d -a 2 -l12 DOMAIN_REPLAY.txt shards/in.
python3 run.py
(cd shards;sha256sum -c ../SHARDS.sha256 >/dev/null)
cat shards/out.?? >REPLAY.log
cmp REPLAY.log EXPECTED.log
python3 - <<'PY'
from pathlib import Path
R=Path('REPLAY.log').read_text().splitlines()
assert len(R)==136 and all(r.split()[-2]=='False' for r in R)
assert sum(int(r.split()[-1]) for r in R)==3116
print('136 exact cubic-triangle domains; 3,116 states; no reduced covers.')
PY
