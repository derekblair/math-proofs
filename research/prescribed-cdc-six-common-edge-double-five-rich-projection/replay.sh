#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
"${LEAN:-lean}" JDirections.lean | diff -u JDirections.log -
python3 J-J-LITERAL.py | diff -u J-J-LITERAL.log -
"${LEAN:-lean}" JProjections.lean | diff -u JProjections.log -
python3 J-J-TWO-RICH-SCALAR.py | diff -u J-J-TWO-RICH-SCALAR.log -
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
"${CXX:-g++}" -std=c++20 -O3 J-J-THREE-RICH-SCALAR-CHECK.cpp -o "$T/check"
"$T/check" | diff -u J-J-THREE-RICH-SCALAR-CHECK.log -
echo COMPLETE
