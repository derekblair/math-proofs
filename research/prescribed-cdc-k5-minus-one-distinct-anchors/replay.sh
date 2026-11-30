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
unset ANCHOR LONG
check(){
 ./run "$1" 0 "$2" > "$3.log"
 ./audit "$1" 0 "$2" > "$3.audit"
 sed '$d' "$3.log" > s1
 sed '$d' "$3.audit" > s2
 cmp s1 s2
 grep -q "^passed $4 max " "$3.log"
 printf '%s ' "$3";tail -1 "$3.log"
}
common(){
 python3 "$here/geo.py"
 check P0.in 2 RESULT0 "$1"
 python3 "$here/more.py"
 check TRI0.in 3 TRIR0 "$2"
 check CAP0.in 2 CAPR0 "$3"
 python3 "$here/extend.py"
}
common 300/310 11/11 398/400
[ ! -s DCAP0.in ] && [ ! -s TCAP0.in ] && [ ! -s QUAD0.in ]
export ANCHOR=1
common 478/590 422/490 5935/6272
check QUAD0.in 4 QUAD0 20/20
check TCAP0.in 3 TCAP0 4035/4080
check DCAP0.in 2 DCAP0 1407/1443
python3 "$here/long.py" one
export LONG=1
check TCAP-LONG.in 3 TCAP-LONG 720/720
check DCAP-LONG.in 2 DCAP-LONG 716/720
python3 "$here/long.py" both
check DCAP-BOTHLONG.in 2 DCAP-BOTHLONG 64/64
