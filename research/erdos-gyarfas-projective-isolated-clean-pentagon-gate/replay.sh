#!/bin/sh
set -eu
cd "$(dirname "$0")"
for p in eligible combined cyclicP1 obstruction;do python3 "$p.py";done
