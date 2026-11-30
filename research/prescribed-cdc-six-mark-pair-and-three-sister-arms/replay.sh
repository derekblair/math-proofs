#!/usr/bin/env bash
set -euo pipefail
parent=$(realpath "$1")
cd "$(dirname "$0")"
src=$PWD
sha256sum -c SOURCE.sha256
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cxx=${CXX:-g++}
root=${CATERPILLAR_DATA:-$d/right.bin}
if [[ ! ${CATERPILLAR_DATA:-} ]]; then
  "$cxx" -O3 -std=c++20 "$parent/closure.cpp" -o "$d/right"
  "$d/right" 500000 "$root" | diff -u "$parent/JOINT.log" -
fi
test "$(sha256sum "$root" | cut -d' ' -f1)" = 4e762f033a40ee711edcf0039b32fb54e60e85187ff774cf82a01ce15c2d62a1
(cd "$d"; python3 "$src/basis3_tablegen.py") | diff -u TABLE3.log -
cmp "$d/TABLE3.txt" TABLE3.txt
cmp "$d/TableRows.txt" TableRows.txt
sed -n '/^def basis : List Data := \[/,/^\]/{/^def/d;/^\]$/d;p;}' TriBasis.lean | diff -u TableRows.txt -
"$cxx" -O3 -std=c++20 tri.cpp -o "$d/closure"
"$cxx" -O3 -std=c++20 tri_check.cpp -o "$d/check"
"$cxx" -O3 -std=c++20 join.cpp -o "$d/join"
"$d/closure" 350000 "$d/left.bin" | diff -u CLOSURE.log -
test "$(sha256sum "$d/left.bin" | cut -d' ' -f1)" = "$(cat STATE-DIGEST.txt)"
"$d/check" "$d/left.bin" "$d/graft.bin" | diff -u CHECK.log -
test "$(sha256sum "$d/graft.bin" | cut -d' ' -f1)" = "$(cat GRAFT-DIGEST.txt)"
"$d/join" "$root" "$d/left.bin" 0 | sed -n '1p;$p' | diff -u EDGE.log -
"$d/join" "$root" "$d/left.bin" 1 | sed -n '1p;$p' | diff -u JUMP.log -
"${LEAN:-lean}" PairBasis.lean | diff -u PAIR-LEAN.log -
"${LEAN:-lean}" TriBasis.lean | diff -u TRI-LEAN.log -
"${LEAN:-lean}" Separator.lean | diff -u SEPARATOR-LEAN.log -
if [[ ${INDEPENDENT_JOIN:-0} == 1 ]]; then
  "$cxx" -O3 -std=c++20 anti-direct.cpp -o "$d/anti"
  "$d/anti" "$root" "$d/left.bin"
  "$d/anti" "$root" "$d/graft.bin"
fi
