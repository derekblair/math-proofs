#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
cc=${CXX:-g++}
"$cc" -std=c++17 -O3 cyclotomic.cc -o cyclotomic -lgmpxx -lgmp
"$cc" -std=c++17 -O3 prime_census.cc -o prime_census
"$cc" -std=c++17 -O3 quartic_batched.cc -o quartic_batched -lgmpxx -lgmp
for k in 3 4 5 6 8 10 12; do ./cyclotomic "$k" 2 1000 > "control-$k.log"; done
python3 controls.py
for k in 5 6 8 10 12; do
  A=1000000000
  if [[ "$k" == 6 ]]; then A=10000000000000; fi
  ./cyclotomic "$k" 2 "$A" > "power-$k.log"
  ./prime_census "$k" 2 "$A" > "independent-$k.log"
done
./prime_census 3 2 10000000000000000 > independent-3.log
python3 check_large.py
bash cubic-quartic/build.sh DisjointPolynomialRoots.lean
(cd cubic-quartic; bash replay.sh)
TRACE_SECOND=1 ./quartic_batched 2 1000000000000000 14 > quartic-batched60.log
diff <(sort quartic-batched60.log) <(sort cubic-quartic/quartic60.log)
if [[ ${1:-} == full ]]; then
  cubic-quartic/pure fwd 2 10000000000000000 15 > cube-full-replay.log
  cmp cube-full-replay.log pure48.log
fi
