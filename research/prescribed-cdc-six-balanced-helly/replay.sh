#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
w=$(mktemp -d); trap 'rm -rf "$w"' EXIT
cat ../prescribed-cdc-four-circuit/states-* > "$w/four_mark_16digits.txt"
(cd "$w"; sha256sum -c "$OLDPWD/FOUR-STATES.sha256")
"${CXX:-c++}" -std=c++20 -O3 helly.cpp -o "$w"/helly
"$w"/helly "$w"/four_mark_16digits.txt "$w"/ghosts.txt 2>&1 | diff -u HELLY.log -
test ! -s "$w"/ghosts.txt
python3 controls.py | diff -u HELLY-CONTROLS.log -
