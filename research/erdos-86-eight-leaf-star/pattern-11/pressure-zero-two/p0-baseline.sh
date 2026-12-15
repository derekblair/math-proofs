#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
i="$1"; name="$2"; count="$3"; l="proof/baseline-$name"
mkdir -p proof
python3 geom13_14.py "$l.cnf" 4 11 --mod4 --direct-count "--near-origin=$i" "--finite-tail-rows=chunks/$name.txt" >"$l.census"
grep -q "^finite group census $count " "$l.census"
set +e
"${CADICAL:-cadical}" --no-binary --lrat "$l.cnf" "$l.lrat.gz" >"$l.solve"
code="$?"
set -e
echo "$code" >"$l.rc"
test "$code" = 20
gzip -cd "$l.lrat.gz" | ./rup "$l.cnf" >"$l.verify"
sha256sum "$l.cnf" >"$l.sha256"
gzip -cd "$l.lrat.gz"|sha256sum|sed "s@ -\$@ $l.lrat@" >>"$l.sha256"
rm -f -- "$l.cnf" "$l.lrat.gz"
