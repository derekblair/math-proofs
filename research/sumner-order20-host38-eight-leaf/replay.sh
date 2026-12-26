#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
x=$(mktemp)
y=$(mktemp)
trap 'rm -f "$x" "$y"' EXIT HUP INT TERM
node --max-old-space-size=2100 balanced20.js pinned-source wide > "$x"
cmp EXPECTED.ndjson "$x"
python3 check-terminal.py "$x" > "$y"
cmp TERMINAL.log "$y"
cat "$y"
printf '%s\n' 'ORDER20-HOST38 EIGHT-LEAF STRATUM CLOSED BY EXACT CHECKS AND TERMINAL SWAP'
