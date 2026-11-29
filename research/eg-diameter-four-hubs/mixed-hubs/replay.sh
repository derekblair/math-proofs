#!/bin/sh
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
sm=SHA256SUMS
sha256sum -c "$sm"
${CXX:-g++} -O3 -std=c++17 n45.cpp -o "$work/n45"
"$work/n45" > "$work/RUN.log"
cmp RUN.log "$work/RUN.log"
tail -n 1 "$work/RUN.log"
for s in n43-t0 n43-regular n43-irregular-canon; do
  "${CXX:-g++}" -O3 -std=c++17 "$s.cpp" -o "$work/$s"
done
"$work/n43-t0" > "$work/N43-T0.log"
"$work/n43-regular" > "$work/N43-REGULAR.log"
for i in 0 1 2; do
  "$work/n43-irregular-canon" "$i" > "$work/N43-CANON$i.log"
done
${CXX:-g++} -O3 -std=c++17 n41-final.cpp -o "$work/n41"
for i in 0 1 2 3; do
  "$work/n41" "$i" > "$work/N41-$i.log"
done
expected="$PWD/EXPECTED-SHA256"
(cd "$work" && sha256sum -c "$expected")
for f in "$work"/N43-*.log "$work"/N41-*.log; do tail -n 1 "$f"; done
