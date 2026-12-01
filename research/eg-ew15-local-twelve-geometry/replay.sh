#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
o=$(mktemp)
trap 'rm -f "$o"' EXIT
python3 inventory.py > "$o"
cmp "$o" REPLAY.log
cat "$o"
