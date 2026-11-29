#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
w=$(mktemp -d); trap 'rm -rf "$w"' EXIT
base=../prescribed-cdc-robust-five
exporter=../prescribed-cdc-robust-five-terminal-lean
cat ../prescribed-cdc-four-circuit/states-* > "$w/four_mark_16digits.txt"
python3 special_seeds.py "$w/four_mark_16digits.txt" | diff -u special.txt -
"${CXX:-c++}" -O3 -std=c++20 "$base/fast.cpp" -o "$w/fast"
"$w/fast" 10000 "$w/states.txt" 2>&1 | diff -u "$base/FAST.log" -
"${CXX:-c++}" -O3 -std=c++20 "$exporter/export.cpp" -o "$w/export"
"$w/export" "$w/states.txt" "$w/ordinary_profiles.txt" 2>&1 | diff -u "$exporter/EXPORT.log" -
"${CXX:-c++}" -O3 -std=c++20 special.cpp -o "$w/special"
"$w/special" "$w/states.txt" special.txt 10000 "$w/special-states.txt" 2>&1 | diff -u SPECIAL.log -
(cd "$w"; sha256sum -c "$OLDPWD/DATA.sha256")
"${CXX:-c++}" -O3 -std=c++20 special_cut.cpp -o "$w/special_cut"
"$w/special_cut" "$w/ordinary_profiles.txt" "$w/special-states.txt" special.txt "$w/ghosts.txt" 2>&1 | diff -u SPECIAL-CUT.log -
diff -u SPECIAL-GHOSTS.txt "$w/ghosts.txt"
python3 special_rows.py "$w/ghosts.txt" | diff -u SPECIAL-AUDIT.log -
