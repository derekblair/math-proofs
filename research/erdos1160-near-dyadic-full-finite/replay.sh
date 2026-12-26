#!/bin/sh
set -eu
p=$(realpath "$1")
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
log=$(mktemp)
trap 'rm -f "$log"' EXIT
python3 erdos1160-near-dyadic-small-full-control.py < "$p" > "$log"
cmp "$log" REPLAY.log
tail -1 "$log"
