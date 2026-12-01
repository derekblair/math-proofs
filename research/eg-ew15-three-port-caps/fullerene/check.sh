#!/bin/sh
set -eu
export LC_ALL=C
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
zfile=$(realpath "$1")
test "$(sha256sum "$zfile" | cut -d' ' -f1)" = c151b33078913bed7f72977821d246c6dda5e01b64a53d963b5f95b65852e634
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
unzip -q "$zfile" -d "$d"
cc -O3 "$d/buckygen-1.1/buckygen.c" -o "$d/buckygen"
c++ -O3 -std=c++17 capcheck.cpp -o "$d/check"
"$d/buckygen" -dS12 39 > "$d/graphs" 2> "$d/g.log"
"$d/check" < "$d/graphs" > "$d/receipt"
diff -u RESULT.log "$d/receipt"
tail -n1 "$d/receipt"
