#!/usr/bin/env bash
set -euo pipefail
parent=$(realpath "$1")
contained=$(realpath "$2")
cap=$(realpath "$3")
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cxx=${CXX:-g++}
root=${CATERPILLAR_DATA:-$d/right.bin}
old=${CONTAINED_DATA:-$d/contained.bin}
python3 fourdata.py "$cap" "$d/four.txt"
test "$(sha256sum "$d/four.txt" | cut -d' ' -f1)" = "$(cat FOUR-DIGEST.txt)"
if [[ ! ${CATERPILLAR_DATA:-} ]]; then
  "$cxx" -O3 -std=c++20 "$parent/closure.cpp" -o "$d/right"
  "$d/right" 500000 "$root" | diff -u "$parent/JOINT.log" -
fi
if [[ ! ${CONTAINED_DATA:-} ]]; then
  "$cxx" -O3 -std=c++20 "$contained/four.cpp" -o "$d/full"
  "$d/full" 450000 "$old" "$d/four.txt" | diff -u "$contained/CLOSURE.log" -
fi
test "$(sha256sum "$root" | cut -d' ' -f1)" = 4e762f033a40ee711edcf0039b32fb54e60e85187ff774cf82a01ce15c2d62a1
test "$(sha256sum "$old" | cut -d' ' -f1)" = 9fbd86e51fba476892e2a8a2be4ca3236535de1f30a37800624222f640207346
"$cxx" -O3 -std=c++20 four.cpp -o "$d/closure"
"$cxx" -O3 -std=c++20 check.cpp -o "$d/check"
"$cxx" -O3 -std=c++20 join.cpp -o "$d/join"
"$d/closure" 450000 "$d/left.bin" "$d/four.txt" | diff -u CLOSURE.log -
test "$(sha256sum "$d/left.bin" | cut -d' ' -f1)" = "$(cat STATE-DIGEST.txt)"
"$d/check" "$d/left.bin" "$d/graft.bin" "$cap" "$old" | diff -u CHECK.log -
test "$(sha256sum "$d/graft.bin" | cut -d' ' -f1)" = "$(cat GRAFT-DIGEST.txt)"
"$d/join" "$root" "$d/left.bin" 0 | sed -n '1p;$p' | diff -u EDGE.log -
"$d/join" "$root" "$d/left.bin" 1 | sed -n '1p;$p' | diff -u JUMP.log -
"${LEAN:-lean}" PairBasis.lean | diff -u PAIR-LEAN.log -
"${LEAN:-lean}" Separator.lean | diff -u SEPARATOR-LEAN.log -
"${LEAN:-lean}" Singleton.lean | diff -u SINGLETON-LEAN.log -
