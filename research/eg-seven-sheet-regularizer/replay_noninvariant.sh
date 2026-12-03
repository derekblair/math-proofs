#!/usr/bin/env bash
# Run from any working directory. New artifacts sit beside the original
# unary.cc, binary.cc, binary_verify.cc and shape_replay.py.
set -euo pipefail
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cxx=${CXX:-g++}
py=${PYTHON:-python3}
export PYTHONDONTWRITEBYTECODE=1
count() { test "$(wc -l < "$1" | tr -d '[:space:]')" = "$2"; }
:>"$tmp/empty.jsonl"
for g in 3 5; do
  "$cxx" -std=c++20 -O3 -DEG_LAST_GAIN="$g" "$here/robust_unary.cpp" -o "$tmp/unary"
  "$cxx" -std=c++20 -O3 -DEG_LAST_GAIN="$g" "$here/robust_binary.cpp" -o "$tmp/binary"
  "$cxx" -std=c++17 -O3 -DEG_LAST_GAIN="$g" "$here/independent_robust_binary.cpp" -o "$tmp/verify"
  "$tmp/unary" 3 > "$tmp/u"
  "$py" "$here/noninvariant_pool.py" "$g" "$tmp/u" > "$tmp/p"
  "$tmp/binary" 3 < "$tmp/p" > "$tmp/b"
  if [ "$g" = 3 ]; then
    count "$tmp/u" 1812; count "$tmp/b" 456841
    higher="$here/radius3-g3-witnesses.jsonl"; count "$higher" 642
  else
    count "$tmp/u" 1812; count "$tmp/b" 459723
    higher="$tmp/empty.jsonl"
  fi
  "$tmp/verify" 3 < "$tmp/b"
  "$py" "$here/replay_noninvariant.py" "$g" 15 "$tmp/u" "$tmp/b" "$higher" --robust --radius 3
done
"$cxx" -std=c++17 -O3 -DEG_LAST_GAIN=5 "$here/unary.cc" -o "$tmp/core-unary"
"$cxx" -std=c++17 -O3 -DEG_LAST_GAIN=5 "$here/binary.cc" -o "$tmp/core-binary"
"$cxx" -std=c++17 -O3 -DEG_LAST_GAIN=5 "$here/binary_verify.cc" -o "$tmp/core-verify"
"$tmp/core-unary" 32 > "$tmp/core-u"
"$py" "$here/noninvariant_pool.py" 5 "$tmp/core-u" > "$tmp/core-p"
"$tmp/core-binary" 32 < "$tmp/core-p" > "$tmp/core-b"
count "$tmp/core-u" 1842; count "$tmp/core-b" 448027
count "$here/core14-g5-witnesses.jsonl" 2101
"$tmp/core-verify" < "$tmp/core-b"
"$py" "$here/replay_noninvariant.py" 5 14 "$tmp/core-u" "$tmp/core-b" "$here/core14-g5-witnesses.jsonl"
