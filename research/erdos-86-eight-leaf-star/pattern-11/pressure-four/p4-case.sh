#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
i="$1"; j="$2"; expected="$3"; label="proof/p4-$i-$j"
mkdir -p proof
python3 geom13_14.py "$label.cnf" 4 11 --mod4 --direct-count "--near-origin=$i" "--origin-p4-core=$j" >"$label.census"
awk -v n="$expected" '$1=="pressure4" && $4==n {ok=1} END{exit !ok}' "$label.census"
set +e
"${CADICAL:-cadical}" --no-binary --lrat "$label.cnf" "$label.lrat.gz" >"$label.solve"
code="$?"
set -e
[ "$code" = 20 ]
gzip -cd "$label.lrat.gz" | ./rup "$label.cnf" >"$label.verify"
if [[ "$i:$j" = 0:0 || "$i:$j" = 1:0 ]];then
 python3 verify_lrat.py "$label.cnf" "$label.lrat.gz" >"$label.verify-python"
 test "$(cat "$label.verify")" = "$(cut -d' ' -f2- "$label.verify-python")"
fi
sha256sum "$label.cnf" >"$label.sha256"
gzip -cd "$label.lrat.gz"|sha256sum|sed "s@ -\$@ $label.lrat@" >>"$label.sha256"
rm -f -- "$label.cnf" "$label.lrat.gz"
