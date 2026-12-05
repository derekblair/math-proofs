#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
python3 boxes.py > "$t/boxes"
cmp "$t/boxes" BOXES.log
python3 control.py > "$t/control"
cmp "$t/control" CONTROL.log
echo P11-TWO-KERNELS-COLD-PASS
