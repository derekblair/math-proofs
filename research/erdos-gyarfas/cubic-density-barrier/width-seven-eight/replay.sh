#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c MANIFEST.sha256
src=$PWD; tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
cxx=${CXX:-c++}
"$cxx" -std=c++20 -O3 emit.cpp -o "$tmp/emit"
"$cxx" -std=c++20 -O3 -Wall -Wextra check.cpp -o "$tmp/check"
cd "$tmp"
for w in 7 8; do
  ./emit "$w" 900000 "widths$w.cert" "widths$w.wit" > "W$w-CERT.log" 2> "W$w-status.log"
  cmp "W$w-CERT.log" "$src/W$w-CERT.log"
  cmp "widths$w.wit" "$src/widths$w.wit"
  max=$((2*w-1))
  ./check "$w" "$max" "widths$w.cert" "widths$w.wit" | tee "W$w-INDEP.log"
  cmp "W$w-INDEP.log" "$src/W$w-INDEP.log"
done
sha256sum -c "$src/CERTIFICATES.sha256"
