#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$here"
sha256sum -c SOURCE.sha256
export PYTHONDONTWRITEBYTECODE=1
"${LEAN:-lean}" Matching.lean
python3 orbit_audit.py
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT HUP INT TERM
python3 shapes.py >"$temp/SHAPES.new"
cmp SHAPES.txt "$temp/SHAPES.new"
python3 literal_case.py >"$temp/LITERAL.new"
cmp LITERAL.json "$temp/LITERAL.new"
for mode in primary audit; do
    flag=""
    if test "$mode" = audit; then flag=-DAUDIT; fi
    "${CXX:-c++}" -O3 -std=c++20 $flag solve.cpp -o "$temp/$mode"
    "$temp/$mode" SHAPES.txt "$temp/$mode.data" >"$temp/$mode.log"
    cat "$temp/$mode.log"
    cmp EXPECTED.txt "$temp/$mode.log"
done
cmp "$temp/primary.data" "$temp/audit.data"
