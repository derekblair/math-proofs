#!/usr/bin/env bash
# Source-only certificate generation and independent literal replay.
set -euo pipefail
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cxx=${CXX:-g++}
py=${PYTHON:-python3}
export PYTHONDONTWRITEBYTECODE=1
: >"$tmp/seed"
count() { test "$(wc -l <"$1" | tr -d '[:space:]')" = "$2"; }
if (($# == 0)); then set -- 3 5; fi
for g in "$@"; do
 case "$g" in
  3) u=1840; b=445954; h=207341; n=198424 ;;
  5) u=1842; b=448027; h=34714; n=28246 ;;
  *) exit 2 ;;
 esac
 for entry in "unary.cc unary" "binary.cc binary" "binary_verify.cc verify"; do
  read -r source name <<<"$entry"
  "$cxx" -std=c++17 -O3 -DEG_LAST_GAIN="$g" "$here/$source" -o "$tmp/$name"
 done
 "$cxx" -std=c++20 -O3 -DLAST_GAIN="$g" "$here/orbit_core_discover.cpp" -o "$tmp/discover"
 "$tmp/unary" 32 >"$tmp/u"
 "$py" "$here/noninvariant_pool.py" "$g" "$tmp/u" >"$tmp/p"
 "$tmp/binary" 32 <"$tmp/p" >"$tmp/b"
 count "$tmp/u" "$u"; count "$tmp/b" "$b"
 "$tmp/verify" <"$tmp/b"
 "$tmp/discover" "$tmp/p" "$tmp/b" "$tmp/seed" 13 34 1000000 >"$tmp/h" 2>"$tmp/log"
 grep -Fx "EXHAUSTED $n" "$tmp/log"
 count "$tmp/h" "$h"
 "$py" "$here/replay_noninvariant.py" "$g" 13 "$tmp/u" "$tmp/b" "$tmp/h"
done
