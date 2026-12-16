#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
artifact="$(pwd)"
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
CXX=${CXX:-g++}
base="$(realpath ../prescribed-cdc-robust-five)"
term="$(realpath ../prescribed-cdc-robust-five-terminal-lean)"
caps="$(realpath ../prescribed-cdc-four-circuit)"
if (( $# == 2 )); then
  cp -- "$1" "$T/ordinary_profiles.txt"
  cp -- "$2" "$T/ordinary_thin.txt"
elif (( $# == 0 )); then
  "$CXX" -O3 -std=c++20 "$base/fast.cpp" -o "$T/fast"
  "$T/fast" 10000 "$T/ordinary_thin.txt" 2>&1 | diff -u "$base/FAST.log" -
  "$CXX" -O3 -std=c++20 "$term/export.cpp" -o "$T/export"
  "$T/export" "$T/ordinary_thin.txt" "$T/ordinary_profiles.txt" 2>&1 | diff -u "$term/EXPORT.log" -
else
  echo "Supply both exact input tables, or neither" >&2; exit 2
fi
cat "$caps"/states-* > "$T/four_mark_16digits.txt"
for src in one_five compress screen anchors special helly_special_cut; do
  "$CXX" -O3 -std=c++20 "$src.cpp" -o "$T/$src"
done
for n in 3 4; do
  "$T/one_five" "$T/four_mark_16digits.txt" "$T/ordinary_profiles.txt" "$n" "$T/seeds$n" "$T/rich$n" 2>&1 |
    diff -u "ONE-FIVE-$n.log" -
  mv "$T/seeds$n" "$T/SEEDS$n.txt"
  test ! -s "$T/rich$n"
done
"$T/compress" "$T/ordinary_profiles.txt" "$T/SEEDS3.txt" "$T/SMALL-SEEDS3.txt" "$T/COMP-CERT3.txt" 2>&1 |
  diff -u COMP3.log -
"$T/screen" "$T/ordinary_profiles.txt" "$T/SMALL-SEEDS3.txt" "$T/SCREENED3.txt" 2>&1 | diff -u SCREEN3.log -
"$T/screen" "$T/ordinary_profiles.txt" "$T/SEEDS4.txt" "$T/SCREENED4.txt" 2>&1 | diff -u SCREEN4.log -
LC_ALL=C sort -u "$T/SCREENED3.txt" "$T/SCREENED4.txt" > "$T/ALL-RESIDUAL.txt"
"$T/anchors" "$T/ordinary_profiles.txt" "$T/ALL-RESIDUAL.txt" "$T/ANCHOR-RESIDUAL.txt" 2>&1 | diff -u ANCHORS.log -
"$T/special" "$T/ordinary_thin.txt" "$T/ANCHOR-RESIDUAL.txt" 20000 "$T/HELLY-SPECIAL-THIN.txt" 2>&1 |
  diff -u HELLY-SPECIAL-THIN.log -
"$T/helly_special_cut" "$T/ordinary_profiles.txt" "$T/HELLY-SPECIAL-THIN.txt" "$T/ANCHOR-RESIDUAL.txt" "$T/HELLY-SPECIAL-GHOSTS.txt" 2>&1 |
  diff -u HELLY-SPECIAL-CUT.log -
python3 audit_ghosts.py "$T/HELLY-SPECIAL-GHOSTS.txt" | diff -u TERMINAL-AUDIT.log -

(cd "$T"; sha256sum -c "$artifact/DATA.sha256")
