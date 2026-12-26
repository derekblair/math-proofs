#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
python3 inventory.py > "$t/inv"
cmp "$t/inv" INV.log
python3 path-boxes.py > "$t/path"
cmp "$t/path" PATH-BOXES.log
python3 triangle-boxes.py > "$t/tri"
cmp "$t/tri" TRIANGLE-BOXES.log
python3 control.py > "$t/control"
cmp "$t/control" CONTROL.log
echo P11-THREE-DIRECT-COLD-PASS
