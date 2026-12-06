#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
python3 inv.py > "$t/inventory"
cmp "$t/inventory" INV.log
python3 control.py > "$t/control"
cmp "$t/control" CONTROL.log
echo SPARSE-P10-BOAT-COLD-PASS
