#!/usr/bin/env bash
set -euo pipefail
main=$(realpath "$1")
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cxx=${CXX:-g++}
"$cxx" -O3 -std=c++20 "$main/closure.cpp" -o "$d/closure"
"$cxx" -O3 -std=c++20 "$main/closure_check.cpp" -o "$d/check"
"$cxx" -I "$main" -O3 -std=c++20 anti-direct.cpp -o "$d/anti"
"$d/closure" 500000 "$d/halves.bin" | diff -u "$main/JOINT.log" -
"$d/check" "$d/halves.bin" "$d/graft.bin" | diff -u "$main/CLOSURE-CHECK.log" -
"$d/anti" "$d/halves.bin" | diff -u EDGE-ANTI.log -
"$d/anti" "$d/halves.bin" "$d/graft.bin" | diff -u JUMP-ANTI.log -
"${LEAN:-lean}" Separator.lean | diff -u SEPARATOR-LEAN.log -
