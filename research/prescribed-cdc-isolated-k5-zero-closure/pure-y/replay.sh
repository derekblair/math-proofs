#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$here"
sha256sum -c SOURCE.sha256
export PYTHONDONTWRITEBYTECODE=1
"${LEAN:-lean}" Witness.lean
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT HUP INT TERM
python3 literal.py >"$temp/LITERAL"
cmp LITERAL.json "$temp/LITERAL"
for impl in primary audit; do
 flag=""
 if test "$impl" = audit; then flag=-DAUDIT; fi
 "${CXX:-c++}" -O3 -std=c++20 $flag y.cpp -o "$temp/$impl"
done
for row in 0-0-4 0-1-3 0-2-2 0-3-1 0-4-0 1-1-2 1-2-1 1-3-0 2-2-0; do
 set -- $(printf '%s\n' "$row" | tr '-' ' ')
 for impl in primary audit; do
  timeout "${MAX_SECONDS:-55}s" "$temp/$impl" "$@" "$temp/$impl.data" >"$temp/$impl.log"
  cat "$temp/$impl.log"
  sed -E 's/exact fallback [0-9]+/exact fallback X/g' "$temp/$impl.log" >"$temp/$impl.compare"
  cmp "expected/$row.txt" "$temp/$impl.compare"
  sha256sum "$temp/$impl.data" | cut -d' ' -f1 | cmp "expected/$row.data.sha256" -
 done
 cmp "$temp/primary.data" "$temp/audit.data"
 python3 orbit_audit.py "$temp/primary.data" "$temp/audit.data"
done
