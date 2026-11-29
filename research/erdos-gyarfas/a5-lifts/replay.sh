#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
c++ -std=c++17 -O3 -Wall -Wextra -Werror scan_a5.cpp -o "$tmp/scan"
c++ -std=c++17 -O3 -Wall -Wextra -Werror check_a5.cpp -o "$tmp/check"
for n in 6 8; do
  STOP_FIRST=1 "$tmp/scan" "$n" >"$tmp/scan-$n" 2>"$tmp/witness-$n" &
  s=$!
  "$tmp/check" "$n" >"$tmp/check-$n" &
  c=$!
  wait "$s"
  wait "$c"
  cat "$tmp/scan-$n" "$tmp/check-$n"
done
grep -Fx '6 raw 1838500 10750220 371280 0 0' "$tmp/scan-6"
grep -Fx '8 raw 74591105 620120215 82887720 960 0' "$tmp/scan-8"
grep -Fx '6 checked 108296 raw 1838500 10750220 371280 0' "$tmp/check-6"
grep -Fx '8 checked 6481490 raw 74591105 620120215 82887720 960' "$tmp/check-8"
test ! -s "$tmp/witness-6"
cmp a5-witnesses.txt "$tmp/witness-8"
python3 verify_witnesses.py
