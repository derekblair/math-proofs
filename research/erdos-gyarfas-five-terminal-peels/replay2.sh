#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
c++ -O3 -Wall -Wextra -Werror -std=c++20 -shared -fPIC path_backend5.cpp -o path_backend5.so
python3 peels2_domains.py >INPUT_REPLAY.txt
cmp INPUT_REPLAY.txt PEEL2_INPUT.txt
python3 cover_peel2_native.py <NATIVE2_CONTROL.txt >CONTROL_REPLAY.log
cmp CONTROL_REPLAY.log ALL_EXPECTED.log
mkdir -p peel2_shards
split -d -a 2 -l16 INPUT_REPLAY.txt peel2_shards/in.
python3 run2.py
(cd peel2_shards; sha256sum -c ../SHARDS.sha256 >/dev/null)
cat peel2_shards/out.?? >FINAL_REPLAY.log
cmp FINAL_REPLAY.log EXPECTED_TWO.log
python3 - <<'PY'
from pathlib import Path
R=Path('FINAL_REPLAY.log').read_text().splitlines()
assert len(R)==223 and all(r.split()[-2]=='False' for r in R)
print(len(R),'exact two-peel profiles;',sum(int(r.rsplit(' ',1)[1]) for r in R),'states; zero reduced covers.')
PY
