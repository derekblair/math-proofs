#!/bin/sh
set -eu
archive="$(cd "$1"; pwd)"
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT
node zero-groups.js "$archive" >"$w/groups.log"
cmp HOST53-GROUPS.log "$w/groups.log"
node overflow-literals.js "$archive/literal63.js" cap12-width7.json cap13-width7.json >"$w/overflow.log"
cmp HOST53-OVERFLOW.log "$w/overflow.log"
node --max-old-space-size=3000 zero-literals.js "$archive/literal63.js" "$archive/LITERALS.ndjson" 28 >"$w/literals.log"
cmp HOST53-LITERALS.log "$w/literals.log"
node signed-census.js >"$w/census.log"
cmp CENSUS-JS.log "$w/census.log"
python3 -B signed-orbits.py >"$w/reference.log"
cmp CENSUS-PYTHON.log "$w/reference.log"
echo "ORDER-28 WHOLE FINITE BRIDGE CHECKS: PASS"
