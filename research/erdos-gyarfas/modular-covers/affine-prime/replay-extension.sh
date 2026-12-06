#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
c++ -std=c++17 -O3 -Wall -Wextra -Werror stratified-cert.cpp -o "$work/prime"
c++ -std=c++17 -O3 -Wall -Wextra -Werror quadratic-cert.cpp -o "$work/quadratic"
python3 verify_cover.py
for p in 2 5 7 13 19; do
  exe=prime
  if (( p == 2 || p == 5 )); then exe=quadratic; fi
  for n in 6 8; do
    "$work/$exe" "$n" "$p" >"$work/log-$n" 2>"$work/cert-$n"
    if grep -q 'not covered' "$work/log-$n"; then cat "$work/log-$n"; exit 1; fi
  done
  python3 -B verify_extension.py --field "$p" "$work/cert-6" "$work/cert-8"
done
