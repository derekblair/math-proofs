#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
G=${CXX:-g++}
LEAN=${LEAN:-lean}
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
"$G" -O3 -Wall -Wextra -std=c++20 global.cpp -o "$T/global"
if [[ ${FULL:-0} == 1 ]]; then
  "$T/global" 100000000000000000000000000 | tee "$T/out"
  diff -u <(head -1 global-26.log) "$T/out"
  python3 -B independent_count.py | tee "$T/totals"
  diff -u canonical-count-26.log "$T/totals"
  python3 -B check.py 10000000000000 "$(python3 -c 'print(10**150)')" | tee "$T/cf"
  diff -u <(head -2 replay-13-150.log) "$T/cf"
else
  "$T/global" 1000000
  python3 -B check.py 10000000 1000000000000000000
fi
"$LEAN" -j1 Approximation.lean
