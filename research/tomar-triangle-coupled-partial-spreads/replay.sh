#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
research=$(CDPATH='' cd -- "${1:-$here/..}" && pwd)
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
cd "$here"; sha256sum -c SOURCE.sha256
node "$research/tomar-triangle-zero-orbits/verify.js" --emit-representatives > "$t/MASTER.log"
printf '%s  %s\n' dc9dc9e40a2850462c18e5b0fb16aa8e75902cad54a29e380013f2e5ca4888f9 "$t/MASTER.log" |sha256sum -c -
sed -n '25,28p' "$t/MASTER.log"|cmp - NEW4.jsonl
python3 zero-check.py NEW4.jsonl|cmp - ZEROS.log
node solver.js NEW4.jsonl 0 4 120000|cmp - BASE.log
TOMAR_BOUNDARY=1 node solver.js NEW4.jsonl 0 4 120000|cmp - GUARD.log
TOMAR_PREFIX=1 TOMAR_INDEX=24 node diagnostics.js NEW4.jsonl GUARD.log 0|cmp - LEAF.log
(cd "$t"; python3 "$research/tomar-triangle-exterior-sample-gates/pg33_fixture.py")
node diagnostics.js "$t/PG-SEED.jsonl" "$t/PG-SAMPLE.jsonl" 0|cmp - PG.log
python3 "$research/tomar-triangle-incremental-opposite-spreads/audit.py" NEW4.jsonl GUARD.log 0|cmp - LITERAL-AUDIT.log
echo 'triangle coupled partial-spread replay passed'
