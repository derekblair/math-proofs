#!/bin/sh
set -eu
cd "$(dirname "$0")"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cp Cert.lean *.py *.cpp *.sha256 *.log gauge-masks.txt "$d/"
cp replay-core.sh "$d/replay.sh"
for x in scan alt; do cat DATA/"$x.log"-*.txt|base64 -d|gzip -dc >"$d/$x.log";done
(cd "$d"; sha256sum -c SOURCE.sha256)
sh "$d/replay.sh"
