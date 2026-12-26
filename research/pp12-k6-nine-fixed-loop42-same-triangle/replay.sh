#!/bin/sh
set -eu
cd "$(dirname "$0")"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cp README.md *.cpp *.py *.log *.sha256 *.lean "$d/"
cp replay-core.sh "$d/replay.sh"
cat DATA/roster-*.txt|base64 -d|gzip -dc >"$d/roster.txt"
sh "$d/replay.sh"
