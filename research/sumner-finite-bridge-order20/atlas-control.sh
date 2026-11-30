#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
g++ -O3 -std=c++20 atlas-control.cpp -o "$tmp/atlas"
for h in 7 8; do
  "$tmp/atlas" "$h" | sort -n > "$tmp/independent"
  {
    sed '/^function replay(/,$d' sumner-order20-n-minus-eleven-replay.js
    printf 'for(const w of adaptive.modelSets(%d)[%d].map(x=>x.word).sort((a,b)=>a-b)) console.log(w);\n' "$h" "$h"
  } | node > "$tmp/authored"
  cmp "$tmp/authored" "$tmp/independent"
  printf 'h=%s exact matched ordered words: %s\n' "$h" "$(wc -l < "$tmp/independent")"
done
