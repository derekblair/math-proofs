#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
python3 control.py > "$t/main"
python3 separation-control.py > "$t/separation"
cmp REPLAY.log "$t/main"; cmp SEPARATION.log "$t/separation"
cat "$t/main" "$t/separation"
