#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
for f in direct_pure pure prime_count2; do
  args=()
  if [[ "$f" != prime_count2 ]]; then args=(-lgmpxx -lgmp); fi
  "${CXX:-g++}" -std=c++17 -O3 -o "$f" "$f.cc" "${args[@]}"
done
python3 wheel_audit.py --output wheel-audit --cxx "${CXX:-g++}"
python3 brute_small.py
./direct_pure fwd 100000 > direct-fwd.log
./direct_pure rev 100000 > direct-rev.log
./pure fwd 2 100000 13 > pure-fwd.log
./pure rev 2 100000 13 > pure-rev.log
./prime_count2 0 9999999999999 2 1000000000001 > independent.log
./pure fwd 2 10000000000000 15 > fwd39.log
./pure rev 2 1000000000000 15 > rev36.log
python3 check.py
bash build.sh -o PureFactorization.olean PureFactorization.lean
bash build.sh -o NormalForm.olean NormalForm.lean
for f in PureNormalForm CubicWheel Rough; do bash build.sh "$f.lean"; done
bash build.sh -o PureNormalForm.olean PureNormalForm.lean
for f in QuarticFactorization QuarticWitnessRemainders FiniteExceptions; do bash build.sh "$f.lean"; done
"${CXX:-g++}" -std=c++17 -O3 quartic.cc -o quartic -lgmpxx -lgmp
"${CXX:-g++}" -std=c++17 -O3 prime_count_quartic.cc -o prime_count_quartic
./prime_count_quartic 0 999999999999999 > quartic60-count.log
TRACE_SECOND=1 ./quartic 2 1000000000000000 14 > quartic60.log
python3 check_quartic.py
