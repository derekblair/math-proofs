#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ "${1:-}" == --fresh ]]; then
  tmp=$(mktemp -d)
  trap 'rm -rf "$tmp"' EXIT
  cp width-scout.js inventory.py join.py wide-residue.sh replay.sh replay-full.sh check-final.py "$tmp"
  (cd "$tmp"; ./replay-full.sh)
  exit
fi
./replay.sh
python3 join.py >SHALLOW-REPLAY.tmp
mv SHALLOW-REPLAY.tmp SHALLOW-REPLAY.json
./wide-residue.sh 8 >WIDE-REPLAY.tmp
mv WIDE-REPLAY.tmp WIDE-REPLAY.json
python3 check-final.py
