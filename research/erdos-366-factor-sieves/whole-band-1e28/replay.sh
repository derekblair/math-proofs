#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
python3 check_report.py
for f in batch pure direct_pure; do
    "${CXX:-g++}" -std=c++17 -O3 -o "$f" "$f.cc" -lgmpxx -lgmp
done
for f in prime_count prime_count2; do
    "${CXX:-g++}" -std=c++17 -O3 -o "$f" "$f.cc"
done
python3 controls.py
python3 brute_small.py
bash build.sh -o PureFactorization.olean PureFactorization.lean
bash build.sh -o NormalForm.olean NormalForm.lean
for f in PureNormalForm Rough CubicWheel; do bash build.sh "$f.lean"; done
if [[ ${1:-} == full ]]; then
    d=$(mktemp -d)
    export LC_ALL=C
    # Generated logs do not alter the included original receipts.
    L=1000000000000000000000000001
    H=10000000000000000000000000000
    ./prime_count "$L" 10000000000000000000000000001 > "$d/independent-count.log" &
    p1=$!
    ./pure fwd 2 10000000000000 15 > "$d/pure39.log" &
    p2=$!
    python3 run_band.py "$L" "$H" 8 16 > "$d/main.log" &
    p3=$!
    for j in "$p1" "$p2" "$p3"; do wait "$j"; done
    python3 check_report.py "$d"
fi
