#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
base=../prescribed-cdc-robust-five
w=$(mktemp -d); trap 'rm -rf "$w"' EXIT
"${CXX:-c++}" -O3 -std=c++20 "$base/fast.cpp" -o "$w/fast"
"$w/fast" 10000 "$w/states.txt" 2>&1 | diff -u "$base/FAST.log" -
(cd "$w"; sha256sum -c "$OLDPWD/$base/STATES.sha256")
"${CXX:-c++}" -O3 -std=c++20 relaxed.cpp -o "$w/relaxed"
"$w/relaxed" "$w/states.txt" "$w/rows" 2>&1 | diff -u RELAXED.log -
diff -u RELAXED-GHOSTS.txt "$w/rows"
"${CXX:-c++}" -O3 -std=c++20 tripods.cpp -o "$w/tripods"
"$w/tripods" | diff -u TRIPODS.log -
python3 check_tripods.py | diff -u TRIPODS-PY.log -
"${LEAN:-lean}" TripodCut.lean | diff -u LEAN.log -
