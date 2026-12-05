#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
research=$(CDPATH='' cd -- "${1:-$here/..}" && pwd)
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
cd "$here"; sha256sum -c SOURCE.sha256
node "$research/tomar-triangle-zero-orbits/verify.js" --emit-representatives > "$t/MASTER.log"
printf '%s  %s\n' dc9dc9e40a2850462c18e5b0fb16aa8e75902cad54a29e380013f2e5ca4888f9 "$t/MASTER.log" | sha256sum -c -
sed -n '573p' "$t/MASTER.log" | cmp - SEED.jsonl
for mode in rectangles incidence;do python3 orbit.py SEED.jsonl "$mode" P3.json |cmp - ORBITS.log;done
export TOMAR_SOLVER="${TOMAR_SOLVER:-$research/tomar-triangle-coupled-partial-spreads/solver.js}"
printf '%s  %s\n' 55925abfec5338ad95bcac10ab00948048d6f91e02699d68c49d75d832986071 "$TOMAR_SOLVER" | sha256sum -c -
node orbit-fibre.js SEED.jsonl 4000000 P1.json |cmp - ORBIT-SCAN.log
node orbit-fibre.js SEED.jsonl 3500000 P2.json |cmp - SCAN2.log
node orbit-fibre.js SEED.jsonl 3500000 P3.json |cmp - SCAN3.log
python3 orbit-audit.py SEED.jsonl SCAN3.log P3.json |cmp - ORBIT-AUDIT.log
python3 witnesses.py > "$t/WITNESSES.jsonl"
python3 "$research/tomar-triangle-incremental-opposite-spreads/audit.py" SEED.jsonl "$t/WITNESSES.jsonl" 0|cmp - POSITIVE-ORBIT-CHECK.log
node "$research/tomar-triangle-exterior-sample-gates/check_gates.js" SEED.jsonl "$t/WITNESSES.jsonl" |cmp - OTHER-GATES.log
echo 'ordered-axis rank572 orbit replay passed'
