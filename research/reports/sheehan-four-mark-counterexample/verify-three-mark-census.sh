#!/usr/bin/env bash
set -euo pipefail
d="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
w="$(mktemp -d)"
trap 'rm -rf "$w"' EXIT
g++ -std=c++20 -O3 "$d/triple-gap-census.cpp" -o "$w/blocks"
g++ -std=c++20 -O3 "$d/triple-literal.cpp" -o "$w/literal"
n=${1:-13}
[[ $n =~ ^(6|7|8|9|10|11|12|13)$ ]]
"$w/blocks" 6 "$n" > "$w/blocks.out"
"$w/literal" 6 "$n" > "$w/literal.out"
diff -u <(head -n "$((n-5))" "$d/triple-gap-6-13.txt") "$w/blocks.out"
diff -u <(head -n "$((n-5))" "$d/triple-literal-6-13.txt") "$w/literal.out"
