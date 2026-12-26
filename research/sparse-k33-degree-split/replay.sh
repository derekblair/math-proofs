#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
z=$(mktemp)
trap 'rm -f "$z"' EXIT HUP INT TERM
python3 control.py > "$z"
cmp "$z" REPLAY.log
cat "$z"
