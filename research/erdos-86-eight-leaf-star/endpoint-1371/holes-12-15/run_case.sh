#!/usr/bin/env bash
set -eu
name="$1"; shift
x="certified/$name"
python3 geom1371.py "$x.cnf" "$@" >"$x.generate"
set +e
"${CADICAL:-cadical}" --lrat --no-binary "$x.cnf" "$x.lrat" >"$x.solve"
code=$?
set -e
if [[ "$code" == 20 ]]; then
    python3 verify_lrat.py "$x.cnf" "$x.lrat" >"$x.verify"
else
    rm -f "$x.lrat"; echo "solver exit $code" >"$x.verify"; exit 1
fi
