#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
cd "$here"
sha256sum -c SOURCE.sha256
"${LEAN:-lean}" Geometry.lean
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT HUP INT TERM
for name in cover dnf-pairs dnf-triples caps cover-any; do
  g++ -O3 -std=c++20 "$name.cpp" -o "$work/$name"
done
cd "$work"
python3 "$here/prepare.py" pairs
./cover PAIR.in 1 > PAIR.out
./dnf-pairs PAIR.in > PAIR-CHECK.out
sed '/^passed/d;s/ states .*//' PAIR.out > P1
sed '/^passed/d;s/ terms .*//' PAIR-CHECK.out > P2
cmp P1 P2
grep '^passed 1229/1318' PAIR.out
python3 "$here/prepare.py" triples
./dnf-triples TRI.in 1 > TRI.out
./cover-any TRI-CHECK.in 1 3 > TRI-CHECK.out
grep '^passed 399/405 max 4055040 den 3145728' TRI.out
grep '^passed 399/405 max 4055040 den 3145728' TRI-CHECK.out
python3 "$here/prepare.py" caps
for info in "TRI-CAP 3 504 1622016" "ONE-CAP 2 6408 2887680"; do
 set -- $info
 ./caps "$1.in" 1 "$2" > "$1.out"
 ./cover-any "$1.in" 1 "$2" > "$1-CHECK.out"
 grep "^passed $3/$3 max $4 den 3145728" "$1.out"
 grep "^passed $3/$3 max $4 den 3145728" "$1-CHECK.out"
done
