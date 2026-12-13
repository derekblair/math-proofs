#!/usr/bin/env bash
set -eu
i="$1"; mode="$2"; l="proof/$mode-$i"
args=(--mod4 --direct-count "--near-origin=$i")
[[ "$mode" == base ]] || args+=(--origin-ext)
[[ "$mode" != bdd ]] || args+=(--bdd)
rm -f -- "$l.verify"
python3 geom13_14.py "$l.cnf" 4 11 "${args[@]}" >"$l.generate"
set +e
"${CADICAL:-cadical}" --lrat --no-binary "$l.cnf" "$l.lrat" >"$l.log"
code="$?"
set -e
echo "$code" >"$l.rc"
if [[ "$code" == 20 ]]; then python3 verify_lrat.py "$l.cnf" "$l.lrat" >"$l.verify";else rm -f "$l.lrat"; exit 1;fi
