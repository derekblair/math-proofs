#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
export PYTHONDONTWRITEBYTECODE=1
T="$(mktemp -d)"
trap 'rm -rf "$T"' EXIT
if (( $# )); then cat "$1" >"$T/four"; else cat "${RESEARCH_ROOT:-..}"/prescribed-cdc-four-circuit/states-* >"$T/four"; fi
printf '%s  %s\n' 92d930731032481c203d5cfbc219245c15c658c5aa51ca550fbf0dfb8f203ac7 "$T/four" | sha256sum -c
python3 EDGE-SMALL-DATA.py "$T/four" > "$T/profiles" 2> "$T/profiles.log"
grep -x 'counts 3 58 9011' "$T/profiles.log"
for a in LOW EXACT; do
  "${CXX:-g++}" -O3 -std=c++20 "CORE-2-OVERLAP-ONE-MONO-$a.cpp" -o "$T/$a"
done
timeout 45s "$T/LOW" "$T/profiles" > "$T/ghosts" 2> "$T/lowlog"
grep -x 'DONE 12 joins 520992 coarse ghosts 3223' "$T/lowlog"
printf '%s  %s\n' 1c3b03955dc9b7096de9c3bff125ffe1558d3ccdc02ca9c8f26eb8639f5a0d2a "$T/ghosts" | sha256sum -c
python3 geometry.py "$T/lowlog"
timeout 100s "$T/EXACT" "$T/profiles" "$T/ghosts" > "$T/exact" 2> "$T/exactlog"
grep -x 'DONE exact refinements from 3223 lower candidates checked 199481 full survivors 0' "$T/exactlog"
test ! -s "$T/exact"
"${LE:-lean}" CutControls.lean
for a in LOW EXACT; do
  "${CXX:-g++}" -O3 -std=c++20 "CORE-2-OVERLAP-ONE-TWO-$a.cpp" -o "$T/TWO-$a"
done
timeout 45s "$T/TWO-LOW" "$T/profiles" > "$T/two-ghosts" 2> "$T/two-lowlog"
grep -x 'DONE 24 joins 1041984 coarse ghosts 3228' "$T/two-lowlog"
printf '%s  %s\n' 988352e7c2f7687c1a6b948b71e404f37b23c9d62a1d94f62b3c494a01b1ddd2 "$T/two-ghosts" | sha256sum -c
python3 geometry.py "$T/two-lowlog" 2
timeout 140s "$T/TWO-EXACT" "$T/profiles" "$T/two-ghosts" > "$T/two-exact" 2> "$T/two-exactlog"
grep -x 'DONE exact refinements from 3228 lower candidates checked 438937 full survivors 0' "$T/two-exactlog"
test ! -s "$T/two-exact"
