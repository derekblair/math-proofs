#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
t=$(mktemp)
trap 'rm -f "$t"' EXIT
python3 check.py > "$t"
cmp "$t" CHECK.log
echo K5-SHARED-ANCHOR-COLD-PASS
