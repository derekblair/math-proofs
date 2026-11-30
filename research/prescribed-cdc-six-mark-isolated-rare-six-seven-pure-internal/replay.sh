#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$here"
sha256sum -c SOURCE.sha256
export PYTHONDONTWRITEBYTECODE=1
"${LEAN:-lean}" High.lean
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT HUP INT TERM
python3 decorated.py 6 7 >"$temp/HIGH"
cmp HIGH.txt "$temp/HIGH"
python3 literal_case.py >"$temp/LITERAL"
cmp LITERAL.jsonl "$temp/LITERAL"
for mode in primary audit; do
 flag=""
 if test "$mode" = audit; then flag=-DAUDIT; fi
 "${CXX:-c++}" -O3 -std=c++20 $flag solve.cpp -o "$temp/$mode"
 timeout "${MAX_SECONDS:-90}s" "$temp/$mode" HIGH.txt "$temp/$mode.data" >"$temp/$mode.log"
 cmp EXPECTED.txt "$temp/$mode.log"
 grep '^final' "$temp/$mode.log"
done
cmp "$temp/primary.data" "$temp/audit.data"

"${LEAN:-lean}" IsolatedResidual.lean
