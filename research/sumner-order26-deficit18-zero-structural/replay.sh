#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
python3 classify-outward-repair3.py GROUPS-H8-{0,1,2,3}.ndjson 2>/dev/null | diff - OUTWARD-REPAIR3-AFTER-H8.log
python3 check-206.py
