#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
research=$(CDPATH='' cd -- "${1:-$here/..}" && pwd)
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
cd "$here"; sha256sum -c SOURCE.sha256
node "$research/tomar-triangle-zero-orbits/verify.js" --emit-representatives > "$t/MASTER.jsonl"
printf '%s  %s\n' dc9dc9e40a2850462c18e5b0fb16aa8e75902cad54a29e380013f2e5ca4888f9 "$t/MASTER.jsonl" | sha256sum -c -
sed -n '17,24p' "$t/MASTER.jsonl" | cmp - NEW8.jsonl
node "$research/tomar-triangle-exterior-exact-cover/exterior.js" "$t/MASTER.jsonl" 16 8 120000 | cmp - BASELINE-NEW8.log
node incremental.js "$t/MASTER.jsonl" 16 8 120000 | cmp - INCREMENTAL-NEW8.log
TOMAR_OPPOSITE=1 node incremental.js "$t/MASTER.jsonl" 16 2 120000 | cmp - GUARD-SEARCH-FIRST2.log
(cd "$t"; python3 "$research/tomar-triangle-exterior-sample-gates/pg33_fixture.py")
node guard-fixtures.js NEW8.jsonl INCREMENTAL-NEW8.log 16 | cmp - GATE-NEW8.log
python3 audit.py NEW8.jsonl INCREMENTAL-NEW8.log 16 | cmp - GATE-NEW8.log
node guard-fixtures.js NEW8.jsonl BASELINE-NEW8.log 16 | cmp - GATE-BASELINE.log
python3 audit.py NEW8.jsonl BASELINE-NEW8.log 16 | cmp - GATE-BASELINE.log
node guard-fixtures.js "$t/PG-SEED.jsonl" "$t/PG-SAMPLE.jsonl" 0 | cmp - GATE-PG.log
python3 audit.py "$t/PG-SEED.jsonl" "$t/PG-SAMPLE.jsonl" 0 | cmp - GATE-PG.log
echo 'triangle incremental clique and opposite-line replay passed'
