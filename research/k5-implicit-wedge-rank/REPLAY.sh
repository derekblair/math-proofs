#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
t=$(mktemp)
trap 'rm -f "$t"' EXIT
python3 control.py > "$t"
cmp REPLAY.log "$t"
cat "$t"
