#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$here"
sha256sum -c SOURCE.sha256
export PYTHONDONTWRITEBYTECODE=1
"${LEAN:-lean}" Witness.lean
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT HUP INT TERM
python3 literal_cases.py >"$temp/LITERALS"
cmp LITERALS.json "$temp/LITERALS"
for impl in main audit; do
 flag=""
 if test "$impl" = audit; then flag=-DAUDIT; fi
 "${CXX:-c++}" -O3 -std=c++20 $flag solver.cpp -o "$temp/$impl"
done
for t in 0 1 3; do
 for impl in main audit; do
  timeout "${MAX_SECONDS:-70}s" "$temp/$impl" "$t" "$temp/$t.$impl.data" >"$temp/$t.$impl.log"
  cat "$temp/$t.$impl.log"
  sed -E 's/exact fallback [0-9]+/exact fallback X/g' "$temp/$t.$impl.log" >"$temp/$t.$impl.compare"
  cmp "EXPECTED-$t.txt" "$temp/$t.$impl.compare"
 done
 cmp "$temp/$t.main.data" "$temp/$t.audit.data"
 python3 orbit_audit.py "$temp/$t.main.data" "$t"
done
