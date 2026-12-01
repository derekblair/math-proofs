#!/bin/sh
set -eu
cd "$(dirname "$0")"
src=$PWD
sha256sum -c SOURCE.sha256
d=$(mktemp -d "${TMPDIR:-/tmp}/sumner-def16-low.XXXXXXXX")
trap 'rm -rf "$d"' EXIT HUP INT TERM
cd "$d"
mkdir n30
node --max-old-space-size=4096 "$src/outward-literals.js" 12 >OUTWARD.ndjson 2>OUTWARD.log
cmp OUTWARD.log "$src/OUTWARD.log"
python3 "$src/inflate.py" 31 <OUTWARD.ndjson >INPUT.ndjson 2>INPUT.log
python3 "$src/inflate.py" 30 <OUTWARD.ndjson >n30/INPUT.ndjson 2>n30/INPUT.log
cmp INPUT.log "$src/INPUT.log"
cmp n30/INPUT.log "$src/n30/INPUT.log"
python3 "$src/compare30.py" >COMPARE30.log
cmp COMPARE30.log "$src/COMPARE30.log"
node --max-old-space-size=4096 "$src/solver.js" INPUT.ndjson 5 3 >SOLVE.json 2>SOLVE.log
cmp SOLVE.log "$src/SOLVE.log"
node --max-old-space-size=4096 "$src/n30/solver30.js" n30/INPUT.ndjson 5 3 >n30/SOLVE.json 2>n30/SOLVE.log
cmp n30/SOLVE.log "$src/n30/SOLVE.log"
sha256sum -c "$src/OUTPUT.sha256"
python3 "$src/audit.py" 31 >AUDIT.log
cmp AUDIT.log "$src/AUDIT.log"
(cd n30; ln -s ../OUTWARD.ndjson OUTWARD.ndjson; python3 "$src/audit.py" 30 >AUDIT.log)
cmp n30/AUDIT.log "$src/n30/AUDIT.log"
cat AUDIT.log n30/AUDIT.log
