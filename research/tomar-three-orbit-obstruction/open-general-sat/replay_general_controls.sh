#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
R="$PWD"
W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT
cd "$W"
cp "$R"/{open_star_sat.py,cnf_common.py,decode_star.py,positive_fixture.json} .
export PYTHONOPTIMIZE=0
python3 open_star_sat.py any positive --fix positive_fixture.json
python3 open_star_sat.py connected negative --fix positive_fixture.json
status=0
"${CADICAL:-cadical}" positive.cnf > positive.log || status=$?
test "$status" = 10
python3 decode_star.py positive positive.log
status=0
"${CADICAL:-cadical}" negative.cnf > negative.log || status=$?
test "$status" = 20
grep 's UNSATISFIABLE' negative.log
