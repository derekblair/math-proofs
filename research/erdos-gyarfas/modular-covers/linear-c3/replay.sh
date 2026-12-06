#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
src="$PWD"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cp both-cert.cpp build_both_variants.py jordan3-cert.cpp "$tmp/"
cd "$tmp"
python3 build_both_variants.py
for f in both-cert triple-cert both-quadratic-cert jordan3-cert; do
  c++ -std=c++17 -O3 -Wall -Wextra -Werror "$f.cpp" -o "$f"
done
run_pair() {
  local exe="$1" n
  shift
  for n in 6 8; do
    "./$exe" "$n" "$@" >"log-$n" 2>"cert-$n"
    if grep -q 'not covered' "log-$n"; then cat "log-$n"; return 1; fi
  done
}
run_pair both-cert 1009
python3 "$src/verify_modules.py" cert-6 cert-8
for p in 2 5 7 13 19 31; do
  exe=triple-cert; args=--three
  if (( p==2 || p==5 )); then exe=both-quadratic-cert; args=--field; fi
  run_pair "$exe" "$p"
  python3 "$src/verify_modules.py" "$args" "$p" cert-6 cert-8
done
run_pair jordan3-cert
python3 "$src/verify_jordan3.py" cert-6 cert-8
