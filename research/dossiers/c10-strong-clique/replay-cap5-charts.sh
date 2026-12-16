#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
for p in paired_skeleton10 completions10; do
  "${CXX:-c++}" -std=c++17 -O3 "$here/$p.cpp" -o "$tmp/$p"
done
"$tmp/paired_skeleton10" 7 5
for k in 4 5 6; do
  "$tmp/paired_skeleton10" "$k" 5 emit | sed -n "s/^G /$k /p" |
    "$tmp/completions10" "$k" 5 >/dev/null 2>"$tmp/chart-$k.log"
  tail -1 "$tmp/chart-$k.log"
done
