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
 printf '%s ' "$4"; tail -1 "$4.log"
}
complete(){
 export SUPPORT=1 SUPPORT_CERT="$tmp/$4.cert"
 compare "$1" "$2" "$3" "$4" "$5"
 grep -q "geometry $6$" "$4.log"
 grep -q "geometry $6$" "$4.audit"
 unset SUPPORT SUPPORT_CERT
}
python3 "$here/geo.py"
compare P13.in 13 2 RESULT13 70/594
python3 "$here/more.py"
compare TRI13.in 13 3 TRIR13 5214/6050
compare CAP13.in 13 2 CAPR13 17430/25152
python3 "$here/extend.py"
complete QUAD13.in 13 4 QUAD13 545/545 5
complete TCAP13.in 13 3 TCAP13 40128/40128 224
complete DCAP13.in 13 2 DCAP13 35394/35394 2466
cat ./*.cert | sort -u > support-certs
./check-support support-certs
