#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
"${LEAN:-lean}" Three.lean
for f in producer independent; do
  "${CXX:-c++}" -O3 -std=c++20 "$f.cpp" -o "$tmp/$f"
  "$tmp/$f" 6 3 > "$tmp/$f.log"
  diff -u THREE.log "$tmp/$f.log"
done
