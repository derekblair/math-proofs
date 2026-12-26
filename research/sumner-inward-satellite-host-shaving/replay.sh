#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
d=$(mktemp)
trap 'rm -f "$d"' EXIT HUP INT TERM
python3 -B controls.py >"$d"
cmp "$d" CONTROL.log
cat "$d"
