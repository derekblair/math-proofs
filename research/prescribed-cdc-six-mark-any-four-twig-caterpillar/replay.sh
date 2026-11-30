#!/usr/bin/env bash
set -euo pipefail
parent=$(realpath "$1")
prior=$(realpath "$2")
cap=$(realpath "$3")
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cxx=${CXX:-g++}
root=${CATERPILLAR_DATA:-$d/right.bin}
old=${PROJECTED_DATA:-$d/old.bin}
if [[ ! ${CATERPILLAR_DATA:-} ]]; then
  "$cxx" -O3 -std=c++20 "$parent/closure.cpp" -o "$d/right"
  "$d/right" 500000 "$root" | diff -u "$parent/JOINT.log" -
fi
if [[ ! ${PROJECTED_DATA:-} ]]; then
  python3 "$prior/fourdata.py" "$cap" "$d/four.txt"
  "$cxx" -O3 -std=c++20 "$prior/four.cpp" -o "$d/prior"
  "$d/prior" 450000 "$old" "$d/four.txt" | diff -u "$prior/CLOSURE.log" -
fi
chk(){ test "$(sha256sum "$1" | cut -d' ' -f1)" = "$2"; }
chk "$cap" 92d930731032481c203d5cfbc219245c15c658c5aa51ca550fbf0dfb8f203ac7
chk "$root" 4e762f033a40ee711edcf0039b32fb54e60e85187ff774cf82a01ce15c2d62a1
chk "$old" "$(cat OLD-DIGEST.txt)"
"$cxx" -O3 -std=c++20 delta.cpp -o "$d/delta"
"$cxx" -O3 -std=c++20 check.cpp -o "$d/check"
"$cxx" -O3 -std=c++20 join.cpp -o "$d/join"
"$d/delta" "$old" "$cap" "$d/left.bin" 180000 | diff -u DELTA.log -
chk "$d/left.bin" "$(cat STATE-DIGEST.txt)"
"$d/check" "$old" "$d/left.bin" "$d/graft.bin" "$cap" | diff -u CHECK.log -
chk "$d/graft.bin" "$(cat GRAFT-DIGEST.txt)"
"$d/join" "$root" "$d/left.bin" 0 | sed -n '1p;$p' | diff -u EDGE.log -
"$d/join" "$root" "$d/left.bin" 1 | sed -n '1p;$p' | diff -u JUMP.log -
"${LEAN:-lean}" Separator.lean | diff -u SEPARATOR-LEAN.log -
"${LEAN:-lean}" Singleton.lean | diff -u SINGLETON-LEAN.log -
