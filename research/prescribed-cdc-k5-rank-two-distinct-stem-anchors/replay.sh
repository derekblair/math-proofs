#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$here"
sha256sum -c SOURCE.sha256
"${LEAN:-lean}" Model.lean
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT HUP INT TERM
for source in run audit; do
  "${CXX:-c++}" -O3 -std=c++20 "$source.cpp" -o "$tmp/$source"
done
cd "$tmp"
export PAIR_HALF=1 ALL_SCORES=1
unset ANCHOR
both(){
 ./run "$1" 0 "$2" > "$3.log"
 ./audit "$1" 0 "$2" > "$3.audit"
 sed '$d' "$3.log" > s1
 sed '$d' "$3.audit" > s2
 cmp s1 s2
 tail -1 "$3.log"
}
python3 "$here/geo.py"
both P0.in 2 P0
grep -q '^passed 63/63 max 2113536 den 3145728 ' P0.log
export ANCHOR=1
python3 "$here/geo.py"
both P0.in 2 RESULT0
grep -q '^passed 119/125 max 4767744 den 3145728 ' RESULT0.log
python3 "$here/more.py"
both TRI0.in 3 T0
both CAP0.in 2 C0
grep -q '^passed 10/10 max 2752512 den 3145728 ' T0.log
grep -q '^passed 384/384 max 2555904 den 3145728 ' C0.log
