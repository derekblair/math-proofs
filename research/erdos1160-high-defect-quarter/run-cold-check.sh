#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
sha256sum -c SEALED.sha256
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT HUP INT TERM
python3 control.py >"$d/check"
diff -u REPLAY.log "$d/check"
cat "$d/check"
