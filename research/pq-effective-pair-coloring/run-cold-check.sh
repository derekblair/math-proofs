#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT HUP INT TERM
python3 control.py > "$w/current"
diff -u REPLAY.log "$w/current"
cat "$w/current"
