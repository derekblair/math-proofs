#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
"${CXX:-c++}" -std=c++20 -O3 necklaces.cpp -o "$t/a"
"${CXX:-c++}" -std=c++20 -O3 fixed-witness.cpp -o "$t/b"
"$t/a" | cmp NECKLACES.log -
"$t/b" | cmp WITNESSES.log -
cat WITNESSES.log
"${LEAN:-lean}" Packing.lean
