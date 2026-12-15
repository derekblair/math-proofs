#!/usr/bin/env bash
set -euo pipefail
d="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
w="$(mktemp -d)"
trap 'rm -rf "$w"' EXIT
lake env lean --root="$d" "$d/MarkedFour.lean"
g++ -std=c++20 -O3 "$d/exact-marked.cpp" -o "$w/blocks"
g++ -std=c++20 -O3 "$d/literal.cpp" -o "$w/literal"
"$w/blocks" 4 8 11 > "$w/blocks.out"
"$w/literal" > "$w/literal.out"
diff -u "$d/four-marked-exact.txt" "$w/blocks.out"
diff -u "$d/literal-replay.txt" "$w/literal.out"
