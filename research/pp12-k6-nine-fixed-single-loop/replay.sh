#!/bin/sh
set -eu
cd "$(dirname "$0")"
r=$(mktemp -d)
trap 'rm -rf "$r"' EXIT
cp *.py *.cpp *.log *.lean *.sha256 README.md "$r/"
cp replay-core.sh "$r/replay.sh"
cat DATA/roster-*.txt|base64 -d|gzip -dc >"$r/roster.txt"
sh "$r/replay.sh"
