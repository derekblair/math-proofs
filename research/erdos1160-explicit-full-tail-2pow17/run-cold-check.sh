#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
sha256sum -c SEALED.sha256
sha256sum -c PINNED-INPUTS.sha256
w=$(mktemp)
trap 'rm -f "$w"' EXIT HUP INT TERM
python3 control.py >"$w"
cmp "$w" REPLAY.log
cat "$w"
