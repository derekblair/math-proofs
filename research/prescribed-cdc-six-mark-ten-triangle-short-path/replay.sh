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
compare P11.in 11 2 RESULT11 140/520
python3 "$here/more.py"
compare TRI11.in 11 3 TRIR11 2737/3226
compare CAP11.in 11 2 CAPR11 14450/18240
python3 "$here/extend.py"
complete QUAD11.in 11 4 QUAD11 442/442 7
complete TCAP11.in 11 3 TCAP11 23472/23472 176
complete DCAP11.in 11 2 DCAP11 16350/16350 873
cat ./*.cert | sort -u > support-certs
./check-support support-certs
