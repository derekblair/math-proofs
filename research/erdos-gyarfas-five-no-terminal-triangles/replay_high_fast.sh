#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
c++ -O3 -Wall -Wextra -Werror -std=c++20 high_domains.cpp -o high_domains
c++ -O3 -Wall -Wextra -Werror -std=c++20 -shared -fPIC path_backend5.cpp -o path_backend5.so
./high_domains >HIGH_RAW_CPP.txt
test "$(wc -l <HIGH_RAW_CPP.txt)" -eq 484003
python3 controls_high.py
python3 cheap_high.py <HIGH_RAW_CPP.txt >HIGH_CHEAP.txt
test "$(wc -l <HIGH_CHEAP.txt)" -eq 12315
python3 high_refine.py <HIGH_CHEAP.txt >REFINE_REPLAY.txt
cmp REFINE_REPLAY.txt HIGH_REFINE.txt
mkdir -p fast_shards
split -d -a 3 -l16 REFINE_REPLAY.txt fast_shards/in.
python3 run_high_fast.py
(cd fast_shards;sha256sum -c ../FAST_SHARDS.sha256 >/dev/null)
cat fast_shards/out.??? >FINAL_HIGH_REPLAY.log
cmp FINAL_HIGH_REPLAY.log EXPECTED_FAST.log
python3 - <<'PY'
from pathlib import Path
from collections import Counter
R=Path('FINAL_HIGH_REPLAY.log').read_text().splitlines()
C=Counter(r.split()[-2] for r in R)
assert len(R)==2157 and C=={'False':2041,'A2':114,'A5':2}
assert sum(int(r.split()[-1]) for r in R)==4414
print('2,157 layouts: 2,041 exact with 4,414 states; 114 A2 and 2 A5 analytic; none survives.')
PY
