#!/usr/bin/env bash
set -euo pipefail
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cxx=${CXX:-g++}
py=${PYTHON:-python3}
export PYTHONDONTWRITEBYTECODE=1
count() { test "$(wc -l < "$1" | tr -d '[:space:]')" = "$2"; }
countgz() { test "$(gzip -cd -- "$1" | wc -l | tr -d '[:space:]')" = "$2"; }
for g in 3 5; do
 "$cxx" -std=c++20 -O3 -DEG_LAST_GAIN="$g" "$here/robust_unary.cpp" -o "$tmp/unary"
 "$cxx" -std=c++20 -O3 -DEG_LAST_GAIN="$g" "$here/robust_binary.cpp" -o "$tmp/binary"
 "$cxx" -std=c++17 -O3 -DEG_LAST_GAIN="$g" "$here/independent_robust_binary.cpp" -o "$tmp/softverify"
 "$cxx" -std=c++20 -O3 -DEG_LAST_GAIN="$g" "$here/independent_strict_binary.cpp" -o "$tmp/strictverify"
 for r in 3 6; do
   "$tmp/unary" "$r" > "$tmp/u$r"
   "$py" "$here/noninvariant_pool.py" "$g" "$tmp/u$r" > "$tmp/p$r"
   "$tmp/binary" "$r" < "$tmp/p$r" > "$tmp/b$r"
 done
 count "$tmp/u3" 1812; count "$tmp/u6" 1139
 strict="$here/radius6-g$g-strict.jsonl.gz"
 soft="$here/radius6-g$g-soft.jsonl.gz"
 if [ "$g" = 3 ]; then
  count "$tmp/b3" 456841; count "$tmp/b6" 827767
  countgz "$strict" 6986; countgz "$soft" 789
 else
  count "$tmp/b3" 459723; count "$tmp/b6" 828906
  countgz "$strict" 1387; countgz "$soft" 284
 fi
 "$tmp/softverify" 3 < "$tmp/b3"
 "$tmp/strictverify" < "$tmp/b6"
 "$py" "$here/replay_radius_six.py" "$g" "$tmp/u6" "$tmp/b6" "$tmp/u3" "$tmp/b3" "$strict" "$soft"
done
