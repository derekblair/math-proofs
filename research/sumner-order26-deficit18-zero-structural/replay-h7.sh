#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
python3 classify-visible-queue4.py 2>/dev/null | diff - VISIBLE-QUEUE4-AFTER-H7.log
python3 check.py
if [ "${1:-}" = "--deep" ]; then
 d=$(mktemp -d); trap 'rm -rf "$d"' EXIT
 node left-aware.js "$d/ndjson" 7 > "$d/json" 2> "$d/err"
 cmp "$d/ndjson" GROUPS-H7.ndjson
 cmp "$d/json" GROUPS-H7.json
 cmp "$d/err" GROUPS-H7.err
 echo ACTUAL-WIDTH49-H7-EXACT
fi
