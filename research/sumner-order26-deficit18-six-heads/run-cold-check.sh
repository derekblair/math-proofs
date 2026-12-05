#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
w=$(mktemp)
trap 'rm -f "$w"' EXIT HUP INT TERM
python3 scaffold-fork2.py >"$w"; cmp "$w" SCAFFOLD-FORK2.log
python3 scaffold-alt-heads.py >"$w"; cmp "$w" SCAFFOLD-ALT-HEADS.log
python3 classify-fork2.py GROUPS-H8-*.ndjson >"$w"; cmp "$w" FORK2-AFTER-H8.log
python3 classify-four-heads.py GROUPS-H8-*.ndjson >"$w"; cmp "$w" FOUR-HEADS-AFTER-H8.log
python3 classify-six-heads.py GROUPS-H8-*.ndjson >"$w"; cmp "$w" SIX-HEADS-AFTER-H8.log
tail -1 "$w"
echo ORDER26-HOST49-SIX-HEADS-EXACT-PARTIAL-PASS
