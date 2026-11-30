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
for a in INV EXACT; do
  "${CXX:-g++}" -O3 -std=c++20 "CORE-2-MIDDLE-5-THIN-$a.cpp" -o "$T/$a"
done
timeout 45s "$T/INV" "$T/profiles" "$T/thin" > "$T/ghosts" 2> "$T/lowlog"
grep -x 'DONE 3 joins 19281888 coarse ghosts 144' "$T/lowlog"
python3 audit.py --roles "$T/lowlog"
timeout 60s "$T/EXACT" "$T/profiles" "$T/ghosts" "$T/thin" > "$T/exact" 2> "$T/exactlog"
grep -x 'DONE exact refinements from 144 lower candidates checked 46516 full survivors 0' "$T/exactlog"
test ! -s "$T/exact"
if [[ ${DIRECT:-0} == 1 ]]; then
  "${CXX:-g++}" -O3 -std=c++20 CORE-2-MIDDLE-5-THIN-LOW.cpp -o "$T/LOW"
  timeout 140s "$T/LOW" "$T/profiles" "$T/thin" > "$T/direct" 2> "$T/directlog"
  grep -x 'DONE 3 joins 19281888 coarse ghosts 144' "$T/directlog"
  diff -u <(sort "$T/direct") <(sort "$T/ghosts")
fi
"${LE:-lean}" InverseControls.lean
for spec in ASYM 24; do
  for kind in INV EXACT; do
    "${CXX:-g++}" -O3 -std=c++20 "CORE-2-MIDDLE-5-THIN-$spec-$kind.cpp" -o "$T/$spec-$kind"
  done
  timeout 105s "$T/$spec-INV" "$T/profiles" "$T/thin" > "$T/$spec-ghosts" 2> "$T/$spec-lowlog"
  timeout 75s "$T/$spec-EXACT" "$T/profiles" "$T/$spec-ghosts" "$T/thin" > "$T/$spec-exact" 2> "$T/$spec-exactlog"
  test ! -s "$T/$spec-exact"
  if [[ "$spec" == ASYM ]]; then
    grep -x 'DONE 5 joins 485521128 coarse ghosts 299' "$T/$spec-lowlog"
    grep -x 'DONE exact refinements from 299 lower candidates checked 126570 full survivors 0' "$T/$spec-exactlog"
    python3 audit.py --roles "$T/$spec-lowlog" --case asym
  else
    grep -x 'DONE 9 joins 1358887635 coarse ghosts 89' "$T/$spec-lowlog"
    grep -x 'DONE exact refinements from 89 lower candidates checked 33682 full survivors 0' "$T/$spec-exactlog"
    python3 audit.py --roles "$T/$spec-lowlog" --case 24
  fi
done
