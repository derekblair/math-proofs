#!/usr/bin/env bash
set -euo pipefail
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cxx=${CXX:-g++}
py=${PYTHON:-python3}
export PYTHONDONTWRITEBYTECODE=1
for g in 5;do
 expect_b=459723; expect_h=47534; expect_n=33041
 for entry in "robust_unary.cpp unary" "robust_binary.cpp binary" "independent_robust_binary.cpp verify";do
  read -r source name <<<"$entry"
  "$cxx" -std=c++20 -O3 -DEG_LAST_GAIN="$g" "$here/$source" -o "$tmp/$name"
 done
 "$tmp/unary" 3 >"$tmp/u"
 "$py" "$here/noninvariant_pool.py" "$g" "$tmp/u" >"$tmp/p"
 "$tmp/binary" 3 <"$tmp/p" >"$tmp/b"
 gzip -cd "$here/partial13-g$g-higher.jsonl.gz" >"$tmp/h"
 test "$(wc -l <"$tmp/u")" = 1812
 test "$(wc -l <"$tmp/b")" = "$expect_b"
 test "$(wc -l <"$tmp/h")" = "$expect_h"
 "$tmp/verify" 3 <"$tmp/b"
 "$py" "$here/replay_g5_partial13_robust.py" "$g" 13 "$tmp/u" "$tmp/b" "$tmp/h" --robust --radius 3 >"$tmp/result"
 grep -F "$g 13 EXHAUSTED $expect_n nodes" "$tmp/result"
done
