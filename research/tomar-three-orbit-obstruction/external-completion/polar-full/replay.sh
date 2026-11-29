#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp "$here"/{enum.cpp,orbit.py,complement_cover.py,trim.py,is_subset.py,verify_rup.py} "$work/"
cd "$work"
"${CXX:-g++}" -O3 -std=c++17 enum.cpp -o enum
./enum >cocliques.txt
python3 -I orbit.py
for pair in "0 geometric" "1 nongeometric"; do
  read -r row tag <<<"$pair"
  pre="polar-complement-$tag"
  python3 -I complement_cover.py "$row" >"$pre.cnf"
  status=0
  "${CADICAL:-cadical}" --lrat --no-binary "$pre.cnf" "$pre.lrat" >"$pre.solver.log" || status=$?
  test "$status" = 20
  grep -Fx 's UNSATISFIABLE' "$pre.solver.log"
  python3 -I trim.py "$pre"
  python3 -I is_subset.py "$pre.cnf" "$pre-trim.cnf"
  python3 -I verify_rup.py "$pre-trim.cnf" "$pre-trim.lrat"
done
