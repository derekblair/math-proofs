#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$here"
sha256sum -c SOURCE.sha256
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT HUP INT TERM
for source in run audit; do
  "${CXX:-c++}" -O3 -std=c++20 "$source.cpp" -o "$tmp/$source"
done
"${LEAN:-lean}" Check.lean
cd "$tmp"
export ALL_SCORES=1
unset PAIR_HALF
both(){
 K=$1; I=$2; NG=$3; O=$4
 ./run "$K$I.in" "$I" "$NG" > "$O$I.log"
 ./audit "$K$I.in" "$I" "$NG" > "$O$I.audit"
 sed '$d' "$O$I.log" > rows1
 sed '$d' "$O$I.audit" > rows2
 cmp rows1 rows2
 printf '%s %s ' "$O" "$I"
 tail -1 "$O$I.log"
}
python3 "$here/geo.py"
for i in 0 1 2 3 4; do both P "$i" 2 RESULT; done
python3 "$here/more.py"
for i in 0 1 2 3 4; do both TRI "$i" 3 TRIR; both CAP "$i" 2 CAPR; done
python3 "$here/extend.py"
for i in 0 1 2 3 4; do
 [ ! -s "QUAD$i.in" ]
 both TCAP "$i" 3 TCAP
 if grep -q '^HARD' "TCAP$i.log"; then exit 1; fi
 if [ "$i" -eq 3 ]; then export PAIR_HALF=1; else unset PAIR_HALF; fi
 both DCAP "$i" 2 DCAP
 if grep -q '^HARD' "DCAP$i.log"; then exit 1; fi
 unset PAIR_HALF
done
