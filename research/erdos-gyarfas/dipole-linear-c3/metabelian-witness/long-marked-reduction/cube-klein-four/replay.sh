#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
out=$(mktemp)
trap 'rm -f "$out"' EXIT
python3 verify_word.py > "$out"
diff -u CHECK.log "$out"
cat "$out"
