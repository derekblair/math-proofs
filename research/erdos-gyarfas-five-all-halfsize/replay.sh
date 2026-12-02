#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
python3 independent_domains.py > RAW_RESIDUAL.replay
cmp RAW_RESIDUAL.replay RAW_RESIDUAL.txt
python3 local_cap.py <RAW_RESIDUAL.replay >CAP_RESIDUAL.replay
cmp CAP_RESIDUAL.replay CAP_RESIDUAL.txt
c++ -O3 -Wall -Wextra -Werror -std=c++20 support_local.cpp -o support_local
./support_local <CAP_RESIDUAL.replay >SUPPORT_RESIDUAL.replay
cmp SUPPORT_RESIDUAL.replay SUPPORT_RESIDUAL.txt
python3 extreme_cap.py 40 <SUPPORT_RESIDUAL.replay >EXTREME_CULLED.replay
cmp EXTREME_CULLED.replay EXTREME_CULLED.txt
grep -vFx -f EXTREME_CULLED.replay SUPPORT_RESIDUAL.replay >EXACT_STAGE1.replay
cmp EXACT_STAGE1.replay EXACT_STAGE1.txt
python3 extreme_cap.py 1000 <SUPPORT_RESIDUAL.replay >EXTREME_LARGE_CULLED.replay
cmp EXTREME_LARGE_CULLED.replay EXTREME_LARGE_CULLED.txt
grep -vFx -f EXTREME_LARGE_CULLED.replay SUPPORT_RESIDUAL.replay > EXACT_INPUT.replay
cmp EXACT_INPUT.replay EXACT_INPUT.txt
python3 - <<'VERIFY_PARTITION'
from pathlib import Path
from scout3 import D
def records(name):
    vals=[tuple(map(int,line.split()[:4])) for line in Path(name).read_text().splitlines()]
    assert len(vals)==len(set(vals))
    return set(vals)
A=records('SUPPORT_RESIDUAL.replay')
C=records('EXTREME_CULLED.replay')
S=records('EXACT_STAGE1.replay')
U=records('EXTREME_LARGE_CULLED.replay')
E=records('EXACT_INPUT.replay')
assert (len(A),len(C),len(S),len(U),len(E))==(3662,2232,1430,2638,1024)
assert C<=U
assert not C&S and A==C|S
assert not U&E and A==U|E
assert len(U-C)==406 and S==(U-C)|E
assert all(not any(D(k+2) for k in P) for P in A)
print('No overlap or omission: 3,662 = 2,232 + 406 + 1,024.')
VERIFY_PARTITION
python3 controls_extreme.py
python3 cover4rings_uncached.py <OPTIMIZATION_CONTROL.txt >UNCACHED.replay
python3 cover4rings_fast.py <OPTIMIZATION_CONTROL.txt >CACHED.replay
cmp UNCACHED.replay CACHED.replay
cmp UNCACHED.replay OPTIMIZATION_CONTROL_EXPECTED.log
if [[ ${2:-python} == native ]]; then
  c++ -O3 -Wall -Wextra -Werror -std=c++20 -shared -fPIC path_backend.cpp -o path_backend.so
  python3 cover4rings_native.py <OPTIMIZATION_CONTROL.txt >NATIVE.replay
  cmp CACHED.replay NATIVE.replay
  export EG_COVER_ENGINE=cover4rings_native.py
fi
python3 run_shards.py "${1:-3}"
(cd shards; sha256sum -c ../SHARD_MANIFEST.sha256 >/dev/null)
python3 validate.py
test -f COMPLETE.log
cmp COMPLETE.log EXPECTED.log
python3 - <<'PY'
from pathlib import Path
L=Path('COMPLETE.log').read_text().splitlines()
assert len(L)==1024 and all(x.split()[-2]=='False' for x in L)
assert sum(int(x.split()[-1]) for x in L)==85718
print('Full generic exact-four residual excluded: 1,024 exact profiles / 85,718 states.')
PY
