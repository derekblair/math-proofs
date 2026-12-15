#!/usr/bin/env bash
set -eu
m="$1"; mode="${2:-cert}"; label="internal-$m"
python3 geom13_14.py "$label.cnf" 4 13 --mod4 --direct-count --internal="$m" >"$label.generate"
opts=()
if [[ "$mode" == cert ]];then opts=(--lrat --no-binary);fi
set +e
if [[ "$mode" == cert ]];then
 "${CADICAL:-cadical}" "${opts[@]}" "$label.cnf" "$label.lrat" >"$label.log"
else
 "${CADICAL:-cadical}" "$label.cnf" >"$label.log"
fi
code="$?"
set -e
echo "$code" >"$label.rc"
if [[ "$code" == 20 && "$mode" == cert ]]; then python3 verify_lrat.py "$label.cnf" "$label.lrat" >"$label.verify"; else rm -f "$label.lrat"; fi
