#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
export PYTHONDONTWRITEBYTECODE=1
T="$(mktemp -d)"
trap 'rm -rf "$T"' EXIT
python3 EDGE-SMALL-DATA.py four_mark_16digits.txt > "$T/profiles" 2> "$T/profiles.log"
grep -x 'counts 3 58 9011' "$T/profiles.log"
for a in LOW EXACT; do
  "${CXX:-g++}" -O3 -std=c++20 "CORE-2-MIDDLE-4-$a.cpp" -o "$T/$a"
done
timeout 45s "$T/LOW" "$T/profiles" > "$T/ghosts" 2> "$T/lowlog"
grep -x 'DONE 7 joins 1823472 coarse ghosts 217' "$T/lowlog"
python3 geometry.py "$T/lowlog"
timeout 45s "$T/EXACT" "$T/profiles" "$T/ghosts" > "$T/exact" 2> "$T/exactlog"
grep -x 'DONE exact refinements from 217 lower candidates checked 42341 full survivors 0' "$T/exactlog"
test ! -s "$T/exact"
for a in LOW EXACT; do
  "${CXX:-g++}" -O3 -std=c++20 "CORE-2-MIDDLE-4-ASYM-$a.cpp" -o "$T/ASYM-$a"
done
timeout 120s "$T/ASYM-LOW" "$T/profiles" > "$T/asym-ghosts" 2> "$T/asym-lowlog"
grep -x 'DONE 10 joins 43633080 coarse ghosts 212' "$T/asym-lowlog"
python3 geometry.py "$T/asym-lowlog" asym
timeout 60s "$T/ASYM-EXACT" "$T/profiles" "$T/asym-ghosts" > "$T/asym-exact" 2> "$T/asym-exactlog"
grep -x 'DONE exact refinements from 212 lower candidates checked 188554 full survivors 0' "$T/asym-exactlog"
test ! -s "$T/asym-exact"
for a in LOW EXACT; do
  "${CXX:-g++}" -O3 -std=c++20 "CORE-2-MIDDLE-4-24-$a.cpp" -o "$T/24-$a"
done
timeout 180s "$T/24-LOW" "$T/profiles" > "$T/24-ghosts" 2> "$T/24-lowlog"
grep -x 'DONE 16 joins 129929616 coarse ghosts 315' "$T/24-lowlog"
python3 geometry.py "$T/24-lowlog" 24
timeout 75s "$T/24-EXACT" "$T/profiles" "$T/24-ghosts" > "$T/24-exact" 2> "$T/24-exactlog"
grep -x 'DONE exact refinements from 315 lower candidates checked 33401 full survivors 0' "$T/24-exactlog"
test ! -s "$T/24-exact"
"${LE:-lean}" CutControls.lean
