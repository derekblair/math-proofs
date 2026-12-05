#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
D=$(mktemp -d)
trap 'rm -rf "$D"' EXIT
"${CXX:-g++}" -O3 -std=c++20 paired.cpp -o "$D/paired"
for B in 4 6; do
 "$D/paired" "$B" | sed -E 's/microseconds [0-9]+/microseconds variable/' | diff -u "CHECK$B.txt" -
done
"${LEAN:-lean}" PairedCaps.lean | diff -u LEAN.log -
echo COMPLETE
