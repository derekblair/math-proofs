#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
sh cold-noear.sh
sh cold-ear.sh
for p in cache-control/*.log; do
  args=$(python3 -c 'import sys,json; a=json.load(open(sys.argv[1]))["rows"][0];print(*(a[k] for k in ("mL","mR","t","first","past"))) ' "$p")
  node suffix53-ear-distance-cache.js $args | diff -u "$p" -
done
