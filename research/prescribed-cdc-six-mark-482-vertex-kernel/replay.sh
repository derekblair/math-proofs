#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
"${LEAN:-lean}" Bound.lean
python3 combine.py
for n in literal independent; do
 "${CXX:-c++}" -O3 -std=c++20 "$n.cpp" -o "$tmp/$n"
 "$tmp/$n" 6 3 70 > "$tmp/$n.log"
 diff -u STATE.log "$tmp/$n.log"
done
