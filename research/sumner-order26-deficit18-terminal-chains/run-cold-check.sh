#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
w=$(mktemp)
trap 'rm -f "$w"' EXIT HUP INT TERM
python3 scaffold-terminal.py >"$w"
cmp "$w" SCAFFOLD-TERMINAL.log
python3 classify-chain312.py GROUPS-H8-*.ndjson >"$w"
cmp "$w" CHAIN312-AFTER-H8.log
python3 classify-chain211-o2.py GROUPS-H8-*.ndjson >"$w"
cmp "$w" CHAIN211-O2-AFTER-H8.log
cat "$w"
echo ORDER26-HOST49-TERMINAL-CHAIN-EXACT-PARTIAL-PASS
