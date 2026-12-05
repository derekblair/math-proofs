#!/usr/bin/env bash
set -euo pipefail
D=$(cd -- "$(dirname -- "$0")" && pwd); cd "$D"; sha256sum -c SOURCE.sha256
mode=all
if [[ $# != 0 ]]; then
  [[ $# == 2 && "$1" == --cache ]]
  cache=$(cd -- "$2" && pwd); mode=cache
fi
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT; cd "$tmp"
build() { for f in "$@"; do "${CXX:-g++}" -O3 -std=c++20 "$D/$f.cpp" -o "$f"; done; }
"${LEAN:-lean}" "$D/TwoMarkerTip.lean"
"${LEAN:-lean}" "$D/FullFullReduction.lean"
if [[ $mode == all ]]; then
  build colour4 pointed5 check5 audit-gauge search grouped-cache-export
  ./colour4 states.txt labelled.txt trans.txt recipes.txt
  ./pointed5 states.txt 40000000 18000 >proper5.log
  grep -F 'COMPLETE exact proper5 width<=64 feasible pointed states 0' proper5.log
  ./check5 POINTED.out states.txt
  python3 "$D/MakeProper.py" states.txt POINTED.out >proper.txt
  printf '%s\n' '79365542cdfa6a904bb8ea8b53cdac6cf64f9add33077624133b5536402fbfd9  proper.txt' | sha256sum -c -
  python3 "$D/tipTwo.py" proper.txt filtered.txt >gauge.log
  printf '%s\n' 'd64caa7fd239cbe3f4c04cc1e75b0929985604e2652c94b119218b9399cbaeab  filtered.txt' | sha256sum -c -
  ./audit-gauge proper.txt
  status=0; ./search proper.txt 85000000 100000 >basal.log || status=$?
  test "$status" -eq 3
  grep -F 'All basal cases pass joins 56708885 states 10823' basal.log
  printf '%s\n' '9ce7e5aa762b4edcfea9f092835e6fa817f0020741dfcec8a5dcbca1d8810259  BASAL.out' | sha256sum -c -
  ./grouped-cache-export filtered.txt BASAL.out 900000000 100000000 200000 > comb.log
  grep -F 'COMPLETE at 29616 states exact 843047646 groups 62548992 scalar avoided 3875847330' comb.log
else
  cp "$cache/COMB.out" .
fi
printf '%s\n' '9390795eeca13f2a4dd468d3b6c1bb9ffbebaa0696071e37a28fae403d5d0efc  COMB.out' | sha256sum -c -
build compress verify-cover terminal terminal-audit
./compress COMB.out 5000 1100000 240 | tee cover.log
grep -F 'COMPLETE 22317 exact orbit covers using 1762 minimum orbits 1072350 distinct placements' cover.log
printf '%s\n' 'c7b887886feab02468b3be923044f52faf0bd66532201c52956969dca9bfa373  MINIMUM-COVER.out' '9d2d8cb705e1d7a72edec7db6a14273b4406373b6e27ae2c17c1f1d7eb1250c1  MINIMUM.out' | sha256sum -c -
./verify-cover COMB.out MINIMUM.out MINIMUM-COVER.out
./terminal MINIMUM.out 0 -1 240 2000000 200000000 > terminal.log
grep -F 'COMPLETE FIRST FULL/FULL SHARD left 1762 right -1 width admissible orbits 91314 scalar graph dead 918 pair graph dead 89406 two-cut lookups 22805513 exact 712800 within 0 pure 0' terminal.log
./terminal-audit MINIMUM.out
echo 'ALL SHAPES EXCLUDED FOR K-FREE FULLY DIRTY WIDTH<=256 EXACT BRANCHES'
