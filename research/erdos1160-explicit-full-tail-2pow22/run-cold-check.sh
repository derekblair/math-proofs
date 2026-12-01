#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
out=$(mktemp)
trap 'rm -f "$out"' EXIT HUP INT TERM
for d in benchmark refinement latest; do
 python3 "$d/control.py" > "$out"
 cmp "$out" "$d/REPLAY.log"
 cat "$out"
done
