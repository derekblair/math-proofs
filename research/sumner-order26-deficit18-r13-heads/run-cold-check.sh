#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
w=$(mktemp)
trap 'rm -f "$w"' EXIT HUP INT TERM
node scaffold-r13.js >"$w"; cmp "$w" SCAFFOLD-R13.log
python3 classify-eight-heads.py GROUPS-H8-*.ndjson >"$w"; cmp "$w" EIGHT-HEADS-AFTER-H8.log
tail -1 "$w"
echo ORDER26-HOST49-TWO-R13-HEADS-EXACT-PARTIAL-PASS
