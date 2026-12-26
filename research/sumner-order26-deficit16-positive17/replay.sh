#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
python3 queue-transfer.py
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT
( python3 host49-low-score.py | node host49-low-core.js ) > "$w/low" & a=$!
python3 signed-census.py > "$w/census" & b=$!
wait "$a"; wait "$b"
cat "$w"/{low,census}
echo ROOT-N26-D16-D17-POSITIVE-AND-CENSUS-PASS
