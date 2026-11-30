#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
"${LEAN:-lean}" Count.lean
"${CXX:-c++}" -O2 -std=c++20 paths.cpp -o "$tmp/paths"
python3 cut.py --rows > "$tmp/cut"
"$tmp/paths" --rows > "$tmp/paths-out"
diff -u "$tmp/cut" "$tmp/paths-out"
tail -9 "$tmp/cut" | diff -u CENSUS.log -
wc -l < "$tmp/cut"
