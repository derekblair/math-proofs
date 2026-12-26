#!/bin/sh
set -eu
test "$#" = 1 || { echo "usage: sh replay.sh predecessor-directory" >&2; exit 2; }
pred=$(realpath "$1")
cd "$(dirname "$0")"
src=$(pwd)
(cd "$pred"; sha256sum -c "$src/PREDECESSOR.sha256")
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp groups51.js "$pred/neg-refine.js" "$pred/group-scout-refined.js" "$work/"
node census-fast.js > "$work/CENSUS-FAST.log"
node census.js > "$work/CENSUS.log"
cmp "$work/CENSUS-FAST.log" CENSUS-FAST.log
cmp "$work/CENSUS.log" CENSUS.log
node direct-arm-literals.js "$pred/literal63.js" b12-remaining.json b11-remaining.json > "$work/DIRECT.log"
(cd "$work"; node groups51.js "$pred/GROUPS.ndjson") > "$work/GROUPS.log"
node GROUP-PARTITION.js "$pred" > "$work/GROUP-PARTITION.log"
node literals51.js "$pred/literal63.js" "$pred/LITERALS.ndjson" 27 > "$work/LITERALS.log"
for f in DIRECT GROUPS GROUP-PARTITION LITERALS; do cmp "$work/$f.log" "$f.log"; done
cat CENSUS.log GROUP-PARTITION.log DIRECT.log GROUPS.log LITERALS.log
