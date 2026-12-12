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
python3 audit.py --text >"$T/thin"
"${CXX:-g++}" -O3 -std=c++20 CORE-2-SMALL-FIVE-END.cpp -o "$T/run"
for v in 3-1 3-2 2-1 2-2; do
 timeout 180s "$T/run" "$T/profiles" "$T/thin" "${v%-*}" "${v#*-}" > "$T/$v.out" 2> "$T/$v.log"
 python3 geometry.py "$T/$v.log" "${v%-*}" "${v#*-}"
done
grep -x 'DONE 10092 scalar viable 2674 thin tests 2674 thin ghosts 0 rich nodes 1343 distinct 451' "$T/3-1.log"
grep -x 'DONE 50460 scalar viable 16006 thin tests 16006 thin ghosts 0 rich nodes 5371 distinct 650' "$T/3-2.log"
grep -x 'DONE 162198 scalar viable 29431 thin tests 29431 thin ghosts 0 rich nodes 10419 distinct 1305' "$T/2-1.log"
grep -x 'DONE 729891 scalar viable 209994 thin tests 209994 thin ghosts 0 rich nodes 46762 distinct 5050' "$T/2-2.log"
"${LE:-lean}" MonoEdgeControls.lean
