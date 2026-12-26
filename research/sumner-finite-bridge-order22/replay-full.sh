#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ "${1:-}" == --fresh ]]; then
 tmp=$(mktemp -d)
 trap 'rm -rf "$tmp"' EXIT
 cp width-scout.js inventory.py join.py wide-residue.sh replay.sh replay-full.sh check-final.py check-long-spoke.py collision-route.sh "$tmp"
 (cd "$tmp"; bash replay-full.sh)
 exit
fi
bash replay.sh
python3 join.py >SHALLOW.json
bash wide-residue.sh 8 >WIDE.json
bash collision-route.sh >COLLISION-ROUTE.json
python3 check-long-spoke.py
python3 check-final.py
