#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT HUP INT TERM
python3 control.py >"$d/actual"
diff -u REPLAY.log "$d/actual"
cat "$d/actual"
