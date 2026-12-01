#!/bin/sh
set -eu
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
python3 check.py > "$d/out"
diff -u EXPECTED.log "$d/out"
cat "$d/out"
