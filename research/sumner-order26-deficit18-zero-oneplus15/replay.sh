#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"; src="$PWD"; sha256sum -c SOURCE.sha256
d=$(mktemp -d);trap 'rm -rf "$d"' EXIT
cp *.js *.cpp *.py *.log *.ndjson *.sha256 "$d"/; cd "$d"
node dump-sk15.js
sha256sum -c SK.sha256
python3 check.py
python3 pure15.py | diff - PURE15.log
MAX=7 node lift-remaining15.js | diff - B15-LIFTS49-H7.log
cmp B15-LIFTS49-H7-OPEN.ndjson "$src/B15-LIFTS49-H7-OPEN.ndjson"
if [ "${1:-}" = "--deep" ]; then
 for l in $(seq 6 12); do
  g++ -std=c++20 -O3 -DLEAF_COUNT="$l" leaf-stratum.cpp -o leaf
  g++ -std=c++20 -O3 -DLEAF_COUNT="$l" score-repair.cpp -o score
  n=$(wc -l < "SK$l.txt")
  ./leaf "SK$l.txt" 27 "$n" >"M27-L$l-RESIDUE.txt" 2>"M27-L$l.log"
  ./score "SK$l.txt" "M27-L$l-RESIDUE.txt" >"M27-L$l-SCORE-REPAIR-RESIDUE.txt" 2>"M27-L$l-SCORE-REPAIR.log"
  SKEL="SK$l.txt" SKCOUNT="$n" SEATS=27 MAX=7 WIDTHS=3,4,5,6,7 IN="M27-L$l-SCORE-REPAIR-RESIDUE.txt" OUT="M27-L$l-H7-OPEN.ndjson" node adaptive-stratum.js >"M27-L$l-H7.log"
  sha256sum -c "LEAF-$l.sha256"
 done
fi
echo 'ACTUAL-HOST49-ALL-1PLUS15-REPLAY-PASS'
