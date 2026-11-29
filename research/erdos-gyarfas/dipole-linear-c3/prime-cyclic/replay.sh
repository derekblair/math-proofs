#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
src="$PWD"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
python3 "$src/generate.py" "$src/.."
for p in 2 5; do
  for mode in coset affine; do
    c++ -O3 -std=c++17 -Wall -Wextra -Werror -DQUOTIENT="$p" "$mode-prime.cpp" -o "$mode"
    "./$mode" 2 >summary 2>"$mode-$p.cert"
    if grep -q 'not covered' summary; then cat summary; exit 1; fi
    awk '$1=="node" && $3>17 {exit 1}' "$mode-$p.cert"
  done
  python3 "$src/verify-prime.py" "$p"
done
sha256sum -c "$src/CERTIFICATES.sha256"
python3 "$src/verify_sharp16.py"
