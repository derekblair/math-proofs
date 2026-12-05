#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
python3 Check.py > "$t/exact"
node Cross.js > "$t/cross"
cmp EXACT.log "$t/exact"
cmp CROSS.log "$t/cross"
cat "$t/exact"
cat "$t/cross"
