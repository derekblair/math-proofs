#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for p in ear-rows/*.log; do
 args=$(python3 -c 'import sys,json; a=json.load(open(sys.argv[1]))["rows"][0];print(*(a[k] for k in ("mL","mR","t","first","past")))' "$p")
 node suffix51-ear-distance.js $args > "$tmp/out"
 diff -u "$p" "$tmp/out"
done
for p in noear-rows/*.log; do
 pair=${p#*/}; pair=${pair%.log}
 e=${pair%-*}; t=${pair#*-}
 node suffix51-noear.js "$e" "$t" > "$tmp/timed"
 node -e 'const z=JSON.parse(require("fs").readFileSync(process.argv[1],"utf8"));delete z.ms;console.log(JSON.stringify(z));' "$tmp/timed" > "$tmp/out"
 diff -u "$p" "$tmp/out"
done
python3 audit.py | diff -u AUDIT.log -
python3 distance-control.py | diff -u distance-control.log -
