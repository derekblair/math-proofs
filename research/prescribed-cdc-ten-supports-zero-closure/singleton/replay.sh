#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$here"
sha256sum -c SOURCE.sha256
export PYTHONDONTWRITEBYTECODE=1
"${LEAN:-lean}" Witness.lean
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT INT TERM HUP
cp *.py "$t/"
awk '$NF>25600 {print $1,$2,$3,$4}' PREVIOUS-RANK2.txt | cmp PAIR-RESIDUAL.txt -
for f in pendant-risk pendant pendant-audit; do
  "${CXX:-c++}" -O3 -std=c++20 "$f.cpp" -o "$t/$f"
done
cd "$t"
python3 catalog_export.py
python3 audit_catalog.py > audit.json
python3 audit-full.py > audit-full.json
python3 - <<'PY'
from catalog_export import printcat
import json
for kind in ('','-full'):
 printcat(json.load(open('audit'+kind+'.json')),'AUDIT-COL'+kind+'.txt')
PY
cmp COL.txt AUDIT-COL.txt
cmp COL-full.txt AUDIT-COL-full.txt
for p in 25600 32768; do
 timeout "${MAX_SECONDS:-75}s" ./pendant-risk "$p" < "$here/PAIR-RESIDUAL.txt" > "RISK-$p"
 timeout "${MAX_SECONDS:-75}s" ./pendant-audit risk "$p" < "$here/PAIR-RESIDUAL.txt" > "AUDIT-RISK-$p"
 cmp "RISK-$p" "AUDIT-RISK-$p"
done
for x in 2 0 1; do
 test "$x" != 2 && p=32768 || p=25600
 timeout "${MAX_SECONDS:-75}s" ./pendant "$x" < "RISK-$p" > "primary-$x.traces" 2>"primary-$x.stats"
 test ! -s "primary-$x.traces"
 timeout "${MAX_SECONDS:-75}s" ./pendant-audit "$x" < "RISK-$p" > "audit-$x"
 tail -1 "primary-$x.stats" | cmp "audit-$x" -
done
cat audit-2 audit-0 audit-1 | tee FINAL.txt
cmp "$here/EXPECTED.txt" FINAL.txt
