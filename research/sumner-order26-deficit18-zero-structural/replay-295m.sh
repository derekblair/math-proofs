#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
python3 queue-full17.py | diff - QUEUE-FULL17.log
python3 classify-outward-repair.py GROUPS-H8-{0,1,2,3}.ndjson 2>/dev/null | diff - OUTWARD-REPAIR-AFTER-H8.log
python3 check-structural.py
