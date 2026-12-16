#!/usr/bin/env bash
set -euo pipefail
src=$(cd -- "$(dirname -- "$0")" && pwd)
cd "$src"
sha256sum -c SOURCE.sha256
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
cxx=${CXX:-g++}
"$cxx" -std=c++20 -O3 "$src/proper4.cpp" -o colours
"$cxx" -std=c++20 -O3 "$src/proper4-caps.cpp" -o caps
"$cxx" -std=c++20 -O3 "$src/audit.cpp" -o audit
./colours states.txt labelled.txt transitions.txt recipes.txt | tee CONTROL.log
./caps labelled.txt recipes.txt caps.txt | tee CAPS.log
./audit | tee AUDIT.log
python3 "$src/three-state-kernel.py" | tee THREE-STATE.log
"${LEAN:-lean}" "$src/FiveCorridor.lean" | tee LEAN.log
sha256sum -c "$src/DATA.sha256"
echo 'EXACT RECURSIVE KERNEL REPLAY COMPLETE'
