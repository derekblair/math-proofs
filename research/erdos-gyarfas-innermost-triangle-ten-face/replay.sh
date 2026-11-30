#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
for mode in primary independent; do
    "${CXX:-c++}" -O3 -std=c++20 "$mode.cpp" -o "$t/$mode"
    "$t/$mode" >"$t/$mode.log"
done
cmp "$t/primary.log" PRIMARY.log
cmp "$t/independent.log" INDEPENDENT.log
cat "$t/independent.log"
"${LEAN:-lean}" BoundaryPacking.lean
