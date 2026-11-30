#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$here"
sha256sum -c SOURCE.sha256
"${LEAN:-lean}" Flip.lean
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT HUP INT TERM
for s in direct direct-audit; do
  "${CXX:-c++}" -O3 -std=c++20 "$s.cpp" -o "$tmp/$s"
  "$tmp/$s" > "$tmp/$s.log"
done
cmp "$tmp/direct.log" "$tmp/direct-audit.log"
grep -x 'labelled 2027025 untyped representative 129109 tagged long tested 2175162 no-rank 31' "$tmp/direct.log"
python3 certify.py MODELS.txt > "$tmp/cert"
python3 check-cert.py "$tmp/cert" "$tmp/direct.log"
