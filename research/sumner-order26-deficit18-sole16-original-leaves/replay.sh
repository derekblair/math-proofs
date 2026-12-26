#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"; sha256sum -c SOURCE.sha256
for s in original4 original4-newqueue qin-weak2; do
  case "$s" in
  original4) o=ORIGINAL4-AFTER-H8.log;;
  original4-newqueue) o=ORIGINAL4-NEWQUEUE-AFTER-H8.log;;
  qin-weak2) o=QIN-WEAK2-AFTER-H8.log;;
  esac
  python3 "classify-$s.py" GROUPS-H8-{0,1,2,3}.ndjson 2>/dev/null | diff - "$o"
done
(cd B15-LEAF5; MAX=7 node balanced-b15-l5.js 2>&1 | diff - REPLAY.log)
python3 check.py
