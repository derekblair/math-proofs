#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
for x in *.js; do
 node "$x" | diff -u "$x.log" -
done
python3 three-check.py | diff -u THREE.log -
