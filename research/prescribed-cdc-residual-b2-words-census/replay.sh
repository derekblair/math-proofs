#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
cd "$here"
sha256sum -c SOURCE.sha256
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT HUP INT TERM
g++ -O3 -std=c++20 residual.cpp -o "$work/residual"
g++ -O3 -std=c++20 independent.cpp -o "$work/audit"
for k in 2 3 4; do
  "$work/residual" "$k"
  "$work/audit" "$k"
  cmp "RESIDUAL-$k.txt" "AUDIT-$k.txt"
done
"$work/audit" 0
sha256sum -c DATA.sha256
