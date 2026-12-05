#!/usr/bin/env bash
set -euo pipefail
src=$(cd -- "$(dirname -- "$0")" && pwd)
cd "$src"
sha256sum -c SOURCE.sha256
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
cxx=${CXX:-g++}
"$cxx" -O3 -std=c++20 "$src/pair-majority.cpp" -o produce
"$cxx" -O3 -std=c++20 "$src/verify.cpp" -o verify
./produce | tee producer.log
grep -F 'full/full joins 304960860 Kneser shortcut 237754440 K-periodic nonmajority 0 K-free nonmajority 0' producer.log
python3 "$src/witness.py" BASIS.out
./verify BASIS.out
"${LEAN:-lean}" "$src/MajorityGate.lean"
echo 'PAIR-SUFFIX MAJORITY REPLAY COMPLETE'
