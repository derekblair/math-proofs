#!/usr/bin/env bash
set -euo pipefail
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
"${CXX:-g++}" -std=c++20 -O3 -DEG_LAST_GAIN=3 "$here/core12_literal_paths.cpp" -o "$tmp/scanner"
for length in 4 8 16 32; do
 result=$("$tmp/scanner" "$length" 1 < "$here/g3-k12-core.txt")
 test "$result" = "EXHAUSTED 0"
 printf 'C%s: %s\n' "$length" "$result"
done
PYTHONDONTWRITEBYTECODE=1 "${PYTHON:-python3}" "$here/verify_g3_k12.py" \
  "$here/g3-k12-core.txt" "$here/g3-k12-no-joins.jsonl"
