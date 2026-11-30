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
for a in LOW TARGETS; do
  "${CXX:-g++}" -O3 -std=c++20 "CORE-2-MIDDLE-5-RICH-$a.cpp" -o "$T/$a"
done
timeout 30s "$T/LOW" "$T/profiles" > "$T/ghosts" 2> "$T/lowlog"
grep -x 'DONE 3 joins 124416 coarse ghosts 14' "$T/lowlog"
timeout 45s "$T/TARGETS" "$T/profiles" "$T/ghosts" > "$T/targets" 2> "$T/exactlog"
grep -x 'DONE exact refinements from 14 lower candidates checked 4670 full survivors 14' "$T/exactlog"
python3 audit.py --targets "$T/targets"
"${LE:-lean}" RichControls.lean
