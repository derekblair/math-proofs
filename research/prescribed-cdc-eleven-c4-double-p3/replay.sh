#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$here"
sha256sum -c SOURCE.sha256
"${LEAN:-lean}" Model.lean
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT HUP INT TERM
for source in support audit check-support; do
  "${CXX:-c++}" -O3 -std=c++20 "$source.cpp" -o "$tmp/$source"
done
cd "$tmp"
export PAIR_HALF=1 ALL_SCORES=1
unset SUPPORT SUPPORT_CERT
compare(){
 ./support "$1" "$2" "$3" > "$4.log"
 ./audit "$1" "$2" "$3" > "$4.audit"
 sed '$d' "$4.log" > A; sed '$d' "$4.audit" > B
 cmp A B
 grep -q "^passed $5 max " "$4.log"
 tail -1 "$4.log"
}
complete(){
 export SUPPORT=1 SUPPORT_CERT="$tmp/$4.cert"
 compare "$1" "$2" "$3" "$4" "$5"
 grep -q "geometry $6$" "$4.log"
 grep -q "geometry $6$" "$4.audit"
 unset SUPPORT SUPPORT_CERT
}
python3 "$here/geo.py"
compare P5.in 5 2 RESULT5 576/734
compare P8.in 8 2 RESULT8 917/1205
python3 "$here/more.py"
compare TRI5.in 5 3 TRIR5 464/621
compare TRI8.in 8 3 TRIR8 1156/1297
compare CAP5.in 5 2 CAPR5 8131/8848
compare CAP8.in 8 2 CAPR8 15636/16128
python3 "$here/extend.py"
complete QUAD5.in 5 4 QUAD5 49/49 18
complete TCAP5.in 5 3 TCAP5 9420/9420 237
complete DCAP5.in 5 2 DCAP5 3024/3024 155
complete QUAD8.in 8 4 QUAD8 15/15 0
complete TCAP8.in 8 3 TCAP8 8460/8460 19
complete DCAP8.in 8 2 DCAP8 1550/1550 14
cat ./*.cert | sort -u > support-certs
./check-support support-certs
