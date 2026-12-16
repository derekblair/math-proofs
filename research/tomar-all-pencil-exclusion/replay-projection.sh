#!/bin/sh
set -eu
cd "$(dirname "$0")"
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
base64 -d CANON-RAW.log.gz.b64 | gzip -dc > "$t/CANON-RAW.log"
base64 -d FULL.log.gz.b64 | gzip -dc > "$t/FULL.log"
node project66.js "$t/CANON-RAW.log" > "$t/REPLAY.log"
cmp "$t/FULL.log" "$t/REPLAY.log"
echo 'Independent full66 projected support stream matched exactly'
