#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
python3 inventory.py > "$t/inv"
cmp "$t/inv" INV.log
python3 check.py > "$t/check"
cmp "$t/check" CHECK.log
echo P11-ALL-NON-K5-COLD-PASS
