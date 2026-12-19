#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
R="$PWD"
W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT
cd "$W"
cp "$R"/{open_tripled_sat.py,decode_tripled_sat.py,plane_gap.py,sat_all_split_fixture.json} .
export PYTHONOPTIMIZE=0
python3 open_tripled_sat.py internal any positive --fix sat_all_split_fixture.json
python3 open_tripled_sat.py internal nonsplit negative --fix sat_all_split_fixture.json
python3 open_tripled_sat.py internal any negativegap --fix sat_all_split_fixture.json --plane-gap
for w in positive negative negativegap; do
 status=0
 "${CADICAL:-cadical}" "$w.cnf" > "$w.log" || status=$?
 if [ "$w" = positive ]; then
  test "$status" = 10
  grep -q '^s SATISFIABLE$' "$w.log"
  python3 decode_tripled_sat.py "$w" "$w.log"
 else
  test "$status" = 20
  grep -q '^s UNSATISFIABLE$' "$w.log"
  echo "PASS adversarial negative control: $w"
 fi
done
