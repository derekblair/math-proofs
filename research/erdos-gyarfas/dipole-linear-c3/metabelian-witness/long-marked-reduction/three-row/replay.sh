#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
out=$(mktemp)
trap 'rm -f "$out"' EXIT
python3 verify_patch.py patch-5.json > "$out"
cmp INDEPENDENT.log "$out"
cat "$out"
