#!/bin/sh
set -eu
cd "$(dirname "$0")"
for p in rights dense4 p5probe paidmore exactbad;do python3 "$p.py";done
