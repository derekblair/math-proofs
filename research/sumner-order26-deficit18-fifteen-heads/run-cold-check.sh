#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
sha256sum -c PINNED-INPUTS.sha256
here=$PWD
old=$PWD/../sumner-order26-deficit18-r13-heads
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT HUP INT TERM
node scaffold-tail.js > "$w/scaffold.log"
cmp "$w/scaffold.log" SCAFFOLDS.log
for n in 2 10 17; do
  python3 make-classify-tail.py ../sumner-order26-deficit18-six-heads/classify-six-heads.py "$n" > "$w/classify-$n.py"
done
cd "$old"
for n in 2 10 17; do
  python3 "$w/classify-$n.py" GROUPS-H8-*.ndjson > "$w/cold-$n.log"
done
cmp "$w/cold-2.log" EIGHT-HEADS-AFTER-H8.log
cd "$w"
sha256sum -c "$here/LEDGERS.sha256"
python3 "$here/accounting.py" cold-2.log cold-10.log cold-17.log > accounting.log
cmp accounting.log "$here/ACCOUNTING.log"
cat accounting.log
echo ORDER26-HOST49-FIFTEEN-HEADS-EXACT-PARTIAL-PASS
