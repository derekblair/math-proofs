#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 control.py > "$tmp/routing"
diff -u REPLAY.log "$tmp/routing"
python3 growing-control.py > "$tmp/growing"
diff -u GROWING.log "$tmp/growing"
