#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
sha256sum -c SEALED.sha256
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT HUP INT TERM
python3 inv.py >"$w/inventory"
python3 control.py >"$w/control"
cmp "$w/inventory" INV.log
cmp "$w/control" CONTROL.log
echo SPARSE-P10-BOAT-COLD-PASS
