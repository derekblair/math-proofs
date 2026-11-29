#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE-SHA256SUMS
g++ -O3 -std=c++20 fast_rup.cc -o rup
g++ -O3 -std=c++20 independent-p4.cc -o count-p4
python3 - <<'PY' | ./count-p4 >fresh-oriented-counts.txt
from p4_ext import cores
for i in (0,1):
 for j,w in enumerate(cores(i)):print(i,j,len(w),*w)
PY
diff cases.txt fresh-oriented-counts.txt
sort -nk3 cases.txt | xargs -L1 -P "${JOBS:-4}" bash p4-case.sh
cat proof/p4-*.sha256 | diff CERTIFICATE-SHA256SUMS -
