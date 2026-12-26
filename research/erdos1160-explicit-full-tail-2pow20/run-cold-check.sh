#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
sha256sum -c SEALED.sha256
out=$(mktemp)
trap 'rm -f "$out"' EXIT HUP INT TERM
python3 control.py > "$out"
cmp "$out" REPLAY.log
cat "$out"
