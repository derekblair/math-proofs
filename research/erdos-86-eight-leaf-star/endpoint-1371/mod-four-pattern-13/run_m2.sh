#!/usr/bin/env bash
set -eu
q="$1"; l="m2-$q"
python3 geom13_14.py "$l.cnf" 4 13 --mod4 --direct-count --internal=2 --q-at-3="$q" >"$l.generate"
set +e
"${CADICAL:-cadical}" --lrat --no-binary "$l.cnf" "$l.lrat" >"$l.log"
code="$?"
set -e
echo "$code" >"$l.rc"
if [[ "$code" == 20 ]]; then python3 verify_lrat.py "$l.cnf" "$l.lrat" >"$l.verify";else rm -f "$l.lrat";fi
