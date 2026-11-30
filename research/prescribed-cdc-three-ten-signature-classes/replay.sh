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
 file=$1; groups=$2; stem=$3; count=$4
 ./support "$file" 0 "$groups" > "$stem.log"
 ./audit "$file" 0 "$groups" > "$stem.audit"
 sed '$d' "$stem.log" > A; sed '$d' "$stem.audit" > B
 cmp A B
 grep -q "^passed $count max " "$stem.log"
 tail -1 "$stem.log"
}
complete(){
 file=$1; groups=$2; stem=$3; count=$4; geom=$5
 export SUPPORT=1 SUPPORT_CERT="$tmp/$stem.cert"
 compare "$file" "$groups" "$stem" "$count"
 grep -q "geometry $geom$" "$stem.log"
 grep -q "geometry $geom$" "$stem.audit"
 unset SUPPORT SUPPORT_CERT
}
python3 "$here/graph_cases.py"
python3 "$here/geo.py"
compare P0.in 2 RESULT0 180/525
python3 "$here/more.py"
compare TRI0.in 3 TRIR0 1802/2312
compare CAP0.in 2 CAPR0 12310/16560
python3 "$here/extend.py"
complete QUAD0.in 4 QUAD0 463/463 0
complete TCAP0.in 3 TCAP0 24480/24480 216
complete DCAP0.in 2 DCAP0 19969/19969 1551
cat ./*.cert | sort -u > support-certs
./check-support support-certs
