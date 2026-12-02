#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
c++ -O2 -std=c++17 -Wall -Wextra -Werror two_pole_exact.cpp -o "$tmp/check"
"$tmp/check" > "$tmp/seen"
diff -u EXPECTED.txt "$tmp/seen"
cat "$tmp/seen"
