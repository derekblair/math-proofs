#!/usr/bin/env bash
set -euo pipefail
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cxx=${CXX:-g++}
py=${PYTHON:-python3}
export PYTHONDONTWRITEBYTECODE=1
: >"$tmp/seed"
for entry in "unary.cc unary" "binary.cc binary" "binary_verify.cc verify";do
 read -r source name <<<"$entry"
 "$cxx" -std=c++17 -O3 -DEG_LAST_GAIN=5 "$here/$source" -o "$tmp/$name"
done
"$cxx" -std=c++20 -O3 -DLAST_GAIN=5 "$here/orbit_core_discover.cpp" -o "$tmp/discover"
"$tmp/unary" 32 >"$tmp/u"
"$py" "$here/noninvariant_pool.py" 5 "$tmp/u" >"$tmp/p"
"$tmp/binary" 32 <"$tmp/p" >"$tmp/b"
test "$(wc -l <"$tmp/u")" = 1842
test "$(wc -l <"$tmp/b")" = 448027
"$tmp/verify" <"$tmp/b"
"$tmp/discover" "$tmp/p" "$tmp/b" "$tmp/seed" 12 34 1000000 >"$tmp/h" 2>"$tmp/log"
grep -Fx 'EXHAUSTED 169571' "$tmp/log"
test "$(wc -l <"$tmp/h")" = 166243
"$py" "$here/replay_noninvariant.py" 5 12 "$tmp/u" "$tmp/b" "$tmp/h"
