#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
out=$(mktemp)
trap 'rm -f "$out"' EXIT HUP INT TERM
python3 check.py > "$out"
cmp "$out" replay.log
cat "$out"
