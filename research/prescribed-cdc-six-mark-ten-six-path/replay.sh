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
compare P14.in 14 2 RESULT14 582/2862
python3 "$here/more.py"
compare TRI14.in 14 3 TRIR14 20222/23388
compare CAP14.in 14 2 CAPR14 83514/109440
python3 "$here/extend.py"
complete QUAD14.in 14 4 QUAD14 2811/2811 0
complete TCAP14.in 14 3 TCAP14 151968/151968 36
complete DCAP14.in 14 2 DCAP14 113807/113807 6143
cat ./*.cert | sort -u > support-certs
./check-support support-certs
