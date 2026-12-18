#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cxx=${CXX:-g++}
"$cxx" -O3 -std=c++20 closure.cpp -o "$d/closure"
"$cxx" -O3 -std=c++20 closure_check.cpp -o "$d/check"
"$cxx" -O3 -std=c++20 join.cpp -o "$d/join"
"$d/closure" 500000 "$d/halves.bin" | diff -u JOINT.log -
test "$(sha256sum "$d/halves.bin" | cut -d' ' -f1)" = "$(cat STATE-DIGEST.txt)"
"$d/check" "$d/halves.bin" "$d/graft.bin" | diff -u CLOSURE-CHECK.log -
"$d/join" "$d/halves.bin" 0 | sed -n '1p;$p' | diff -u EDGE.log -
"$d/join" "$d/halves.bin" 1 | sed -n '1p;$p' | diff -u JUMP.log -
"${LEAN:-lean}" Local.lean | diff -u LEAN.log -
if [[ ${INDEPENDENT_JOIN:-0} = 1 ]]; then
  "$cxx" -O3 -std=c++20 anti.cpp -o "$d/anti"
  "$d/anti" "$d/halves.bin"
  "$d/anti" "$d/halves.bin" "$d/graft.bin"
fi
