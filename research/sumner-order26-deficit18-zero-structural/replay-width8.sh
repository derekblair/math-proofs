#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
python3 check.py # exact prior H7 arithmetic
if [ "${1:-}" = "--deep-h8" ]; then
 d=$(mktemp -d); trap 'rm -rf "$d"' EXIT
 cp *.js GROUPS-H7.ndjson "$d"/
 for j in 0 1 2 3; do
  (cd "$d"; node evaluate8.js 49 "$j" 4) >"$d/out$j" 2>"$d/err$j"
  cmp "$d/out$j" "GROUPS-H8-$j.ndjson"; cmp "$d/err$j" "GROUPS-H8-$j.err"
 done
fi
d=$(mktemp -d); trap 'rm -rf "$d"' EXIT
cp *.py GROUPS-H7.ndjson GROUPS-H8-*.ndjson "$d"/
(cd "$d"; python3 consume-zero8.py --headpair) | diff - D18-AFTER-H8-CONTROL.log
for f in VISIBLE-QUEUE4-AFTER-H8.log HEADPAIR-D18-AFTER-H8.ndjson HEADPAIR-D18-AFTER-H8.log; do cmp "$d/$f" "$f"; done
echo 'ACTUAL-HOST49-D18-ZERO-H8-DISJOINT-PARTIAL-PASS'
