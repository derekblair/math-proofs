#!/bin/bash
set -euo pipefail
python3 check_catalog.py
C=${CADICAL_BIN:-cadical}
for i in 0 1; do
  python3 satfixed.py 0 "$i"
  s=0
  "$C" --lrat --no-binary star.cnf "k20-replayed-$i.lrat" > "k20-replayed-$i.log" || s=$?
  test "$s" = 20
  python3 verify_lrat.py star.cnf "k20-replayed-$i.lrat"
done
bash build.sh StarEightArithmetic.lean
